#!/usr/bin/env python3
"""Descarga: copia cartões de câmera e de som para dois ou mais HDs ao mesmo tempo, confere cada cópia por hash
lendo do disco (não do cache) e organiza a diária na convenção do curso de assistência:

    <PASTA DO PROJETO>/
      _DESCARGAS/descargas.json          índice de tudo o que já foi descarregado (rolos, impressão dos cartões)
      D01_261208/
        00_RELATORIOS/                   A001.md5, A001.json, A001_tecnico.csv, LOG_A001.csv, RELATORIO_D01_261208.html
        01_CAMERAS/CAM_A_FX3/A001/...    o cartão inteiro, com a estrutura original (M4ROOT/... ou PRIVATE/M4ROOT/...)
        02_SOM-DIRETO/SD001/...

Só biblioteca padrão (Python 3.9+). ffprobe é opcional: com ele, o relatório traz TC, duração, fps e alertas de
especificação; sem ele, a cópia e a conferência funcionam igual.

    python3 descarga.py app --projeto projeto.json           abre o app no navegador
    python3 descarga.py copiar --projeto projeto.json --origem /Volumes/CARTAO --fonte A --destinos /Volumes/HD1 /Volumes/HD2
    python3 descarga.py verificar /Volumes/HD2/PROJETO/D01_261208     confere de novo pelos .md5 (ex.: o HD do produtor)
"""
from __future__ import annotations

import argparse
import array
import cmath
from collections import Counter
import csv
import datetime as dt
import functools
import hashlib
import html
import io
import json
import math
import multiprocessing
import operator
import os
import queue
import re
import secrets
import shutil
import socket
import stat
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import threading
import time
import traceback
import unicodedata
import webbrowser
import xml.etree.ElementTree as ET
from fractions import Fraction
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, quote, urlparse

VERSAO = "1.24"
REPO = "lucasdomires/descarga"  # de onde vêm as atualizações
BLOCO = 8 * 1024 * 1024
MARGEM_LIVRE = 1024 ** 3  # 1 GB a mais do que o necessário em cada destino
PARCIAL = ".descarga-parcial"
IGNORAR = {".DS_Store", ".Spotlight-V100", ".Trashes", ".fseventsd", ".TemporaryItems", ".DocumentRevisions-V100",
           "System Volume Information", ".apdisk", "$RECYCLE.BIN"}
EXT_VIDEO = {".mp4", ".mov", ".mxf", ".braw", ".r3d", ".crm", ".mts", ".m2ts", ".m4v", ".avi", ".ari", ".insv"}
EXT_RAW = {".crm"}  # RAW que o ffmpeg não abre: o frame sai pelo Resolve (Canon RAW, medido no 21.1.2)
EXT_AUDIO = {".wav", ".bwf", ".mp3", ".aif", ".aiff", ".m4a", ".flac"}
RE_DIARIA = re.compile(r"^D(\d{2,3})_(\d{6})$")
PASTA_REL = "00_RELATORIOS"
PASTA_INDICE = "_DESCARGAS"
MAC = sys.platform == "darwin"

if MAC:
    import fcntl


class Falhou(Exception):
    pass


class Cancelado(Exception):
    pass


# ───────────────────────────── utilidades ─────────────────────────────

def agora() -> str:
    return dt.datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def humano(n: float) -> str:
    for u in ("B", "KB", "MB", "GB", "TB"):
        if abs(n) < 1024 or u == "TB":
            return f"{n:.0f} {u}" if u in ("B", "KB") else f"{n:.1f} {u}".replace(".", ",")
        n /= 1024
    return str(n)


def duracao_txt(s: float) -> str:
    s = int(round(s))
    return f"{s // 3600}h{(s % 3600) // 60:02d}m{s % 60:02d}s" if s >= 3600 else f"{s // 60}m{s % 60:02d}s"


def sem_cache(f) -> None:
    """Liga F_NOCACHE: a escrita não fica no cache e a releitura de conferência vem do disco de verdade."""
    if MAC:
        try:
            fcntl.fcntl(f.fileno(), fcntl.F_NOCACHE if hasattr(fcntl, "F_NOCACHE") else 48, 1)
        except OSError:
            pass


def sincronizar_disco(f) -> None:
    f.flush()
    if MAC:
        try:
            fcntl.fcntl(f.fileno(), fcntl.F_FULLFSYNC if hasattr(fcntl, "F_FULLFSYNC") else 51)
            return
        except OSError:
            pass
    os.fsync(f.fileno())


def gravar_json(p: Path, dados) -> None:
    """Troca o arquivo de uma vez, só depois de o disco confirmar. Um que estava danificado fica guardado ao lado."""
    tmp = p.with_name(p.name + ".tmp")
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(dados, f, ensure_ascii=False, indent=1)
        sincronizar_disco(f)
    if json_danificado(p):
        os.replace(p, p.with_name(f"{p.stem}_danificado_{time.time_ns()}{p.suffix}"))
    os.replace(tmp, p)


def json_danificado(p: Path) -> bool:
    """O arquivo existe, mas não dá para ler (HD tirado sem ejetar, disco com defeito)."""
    try:
        return not isinstance(json.loads(p.read_bytes()), dict)
    except FileNotFoundError:
        return False
    except (OSError, ValueError):
        return True


def ler_json(p: Path, padrao):
    try:
        with open(p, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return padrao


VIRADA_PADRAO = 6  # até as 6h da manhã, a diária ainda é a do dia anterior (descarga depois da meia-noite)


def virada_ok(v) -> int:
    try:
        h = int(v)
    except (TypeError, ValueError):
        raise Falhou(f"virada da diária '{v}' não é uma hora (0 a 12)")
    if not 0 <= h <= 12:
        raise Falhou(f"virada da diária {h}h fora de 0 a 12")
    return h


def hoje_da_diaria(cfg: dict, agora: dt.datetime | None = None) -> dt.date:
    """A data da diária que está rolando agora: antes da hora da virada, ainda é o dia anterior."""
    agora = agora or dt.datetime.now()
    h = cfg.get("virada", VIRADA_PADRAO)
    return agora.date() - dt.timedelta(days=1) if agora.hour < h else agora.date()


def carregar_projeto(caminho: Path) -> dict:
    cfg = ler_json(caminho, None)
    if not cfg:
        raise Falhou(f"não consegui ler o projeto {caminho}")
    for k in ("projeto", "pasta", "fontes"):
        if k not in cfg:
            raise Falhou(f"o projeto {caminho} não tem a chave '{k}'")
    cfg.setdefault("hash", "md5")
    cfg.setdefault("copias_minimas", 2)
    cfg["conferir_origem"] = bool(cfg.get("conferir_origem"))
    cfg.setdefault("especificacao", {})
    cfg["ficha"] = ficha_limpa(cfg.get("ficha"))
    cfg["equipes"] = equipes_limpas(cfg.get("equipes"))
    cfg["virada"] = virada_ok(cfg.get("virada", VIRADA_PADRAO))
    cfg["_caminho"] = str(Path(caminho).expanduser().resolve())
    return cfg


# ───────────────────────────── editar, criar e trocar de projeto ─────────────────────────────

HASHES = ("xxh64", "md5", "sha1", "sha256", "sha512")
TIPOS_FONTE = ("camera", "som", "outro")
RE_PREFIXO = re.compile(r"^[A-Z]{1,2}$")  # o rolo vira prefixo + 3 dígitos (A001, SD001): o kit de sync reconhece


def nome_pasta(s: str) -> str:
    """Texto → nome de pasta seguro: sem acento, maiúsculas, só letras, números, _ e -."""
    s = unicodedata.normalize("NFKD", str(s)).encode("ascii", "ignore").decode()
    return re.sub(r"_+", "_", re.sub(r"[^A-Za-z0-9_-]+", "_", s)).strip("_-").upper()


def projeto_modelo(nome: str) -> dict:
    return {"projeto": nome, "producao": "", "pasta": nome_pasta(nome) or "PROJETO", "hash": "md5",
            "copias_minimas": 2, "conferir_origem": True, "virada": VIRADA_PADRAO, "miniaturas": {"largura": 480, "janela": None},
            "especificacao": {"video": {}, "audio": {}}, "ficha": [],
            "fontes": [{"id": "A", "nome": "CAM A", "tipo": "camera", "pasta": "01_CAMERAS/CAM_A", "rolo": "A"},
                       {"id": "SD", "nome": "Som direto", "tipo": "som", "pasta": "02_SOM-DIRETO", "rolo": "SD"},
                       {"id": "F", "nome": "Fotos / celular", "tipo": "outro", "pasta": "03_OUTROS/FOTOS", "rolo": "F"}]}


def pasta_rel_ok(s: str) -> str:
    s = unicodedata.normalize("NFKD", str(s)).encode("ascii", "ignore").decode().replace("\\", "/")
    partes = [re.sub(r"[^A-Za-z0-9_.-]+", "_", x.strip()).strip("_") for x in s.split("/") if x.strip()]
    if not partes or any(not x or x in (".", "..") or x.startswith(".") for x in partes):
        raise Falhou(f"pasta inválida: '{s}'")
    return "/".join(partes)


def validar_projeto(novo: dict, antigo: dict | None, usados: set, forcar: bool = False) -> dict:
    """Confere e limpa o projeto vindo do editor. 'usados' = fontes que já têm rolos descarregados: mudar o prefixo
    ou a pasta delas separa o material, então só com 'forcar'."""
    nome = str(novo.get("projeto") or "").strip()
    if not nome:
        raise Falhou("o projeto precisa de um nome")
    pasta = nome_pasta(novo.get("pasta") or nome)
    if not pasta:
        raise Falhou("a pasta do projeto nos HDs ficou vazia")
    alg = str(novo.get("hash") or "md5").lower()
    if alg not in HASHES:
        raise Falhou(f"conferência '{alg}' não existe (use {', '.join(HASHES)})")
    try:
        copias = int(novo.get("copias_minimas") or 2)
    except ValueError:
        raise Falhou("cópias mínimas precisa ser um número")
    if not 1 <= copias <= 6:
        raise Falhou("cópias mínimas: de 1 a 6")
    mini = novo.get("miniaturas") or {}
    try:
        janela = float(mini["janela"]) if mini.get("janela") not in (None, "", 0) else None
        largura = int(mini.get("largura") or 480)
    except (ValueError, TypeError):
        raise Falhou("janela ou largura do frame inválida")
    esp_in = novo.get("especificacao") or {}
    v_in, a_in = esp_in.get("video") or {}, esp_in.get("audio") or {}
    video, audio = {}, {}
    if v_in.get("fps"):
        f = fps_num(str(v_in["fps"]))
        if not f:
            raise Falhou(f"fps inválido: {v_in['fps']}")
        video["fps"] = f"{f.numerator}/{f.denominator}"
    if v_in.get("largura") or v_in.get("altura"):
        try:
            video["largura"], video["altura"] = int(v_in["largura"]), int(v_in["altura"])
        except (KeyError, ValueError, TypeError):
            raise Falhou("resolução: preencha largura e altura")
    if v_in.get("pix_fmt"):
        video["pix_fmt"] = str(v_in["pix_fmt"])
    if v_in.get("audio_obrigatorio"):
        video["audio_obrigatorio"] = True
    for k in ("taxa", "bits"):
        if a_in.get(k):
            try:
                audio[k] = int(a_in[k])
            except (ValueError, TypeError):
                raise Falhou(f"som: {k} inválido")
    if a_in.get("codec"):
        audio["codec"] = str(a_in["codec"])
    fontes, ids, prefixos, pastas = [], set(), set(), set()
    for i, f in enumerate(novo.get("fontes") or [], 1):
        prefixo = str(f.get("rolo") or "").strip().upper()
        if not RE_PREFIXO.match(prefixo):
            raise Falhou(f"fonte {i}: o prefixo do rolo é 1 ou 2 letras (ex.: A, B, SD), veio '{prefixo}'")
        fid = str(f.get("id") or prefixo).strip().upper()
        nomef = str(f.get("nome") or "").strip() or prefixo
        tipo = f.get("tipo") if f.get("tipo") in TIPOS_FONTE else "outro"
        pr = pasta_rel_ok(f.get("pasta") or "")
        if fid in ids or prefixo in prefixos:
            raise Falhou(f"o prefixo {prefixo} aparece em duas fontes")
        if pr in pastas:
            raise Falhou(f"a pasta {pr} aparece em duas fontes")
        ids.add(fid), prefixos.add(prefixo), pastas.add(pr)
        item = {"id": fid, "nome": nomef, "tipo": tipo, "pasta": pr, "rolo": prefixo}
        eq = equipe_limpa(f.get("equipe"))
        if eq:
            item["equipe"] = eq
        curva = str(f.get("curva") or "").strip()
        if curva and curva != "nenhuma":
            if curva not in CURVAS and not curva.lower().endswith(".cube"):
                raise Falhou(f"fonte {nomef}: curva '{curva}' não existe (nenhuma, slog3, clog2 ou um "
                             f"arquivo .cube)")
            item["curva"] = curva
        fontes.append(item)
    if not fontes:
        raise Falhou("o projeto precisa de pelo menos uma fonte")
    if antigo and not forcar:
        problemas = []
        velhas = {f["id"]: f for f in antigo.get("fontes", [])}
        novas = {f["id"]: f for f in fontes}
        for fid in sorted(usados & set(velhas)):
            if fid not in novas:
                problemas.append(f"a fonte {velhas[fid]['nome']} ({fid}) foi tirada, mas já tem rolos descarregados")
            elif (novas[fid]["pasta"], novas[fid]["rolo"]) != (velhas[fid]["pasta"], velhas[fid]["rolo"]):
                problemas.append(f"a fonte {velhas[fid]['nome']} ({fid}) mudou de pasta ou de prefixo, mas já tem rolos")
        if usados and pasta != antigo.get("pasta"):
            problemas.append(f"a pasta do projeto nos HDs mudou de {antigo.get('pasta')} para {pasta}, mas os HDs já "
                             "têm material na antiga")
        if problemas:
            raise Falhou("CONFIRMAR: " + "; ".join(problemas) + ". O material já descarregado fica onde está e o novo "
                         "vai para o lugar novo.")
    out = {"projeto": nome, "producao": str(novo.get("producao") or "").strip(), "pasta": pasta, "hash": alg,
           "copias_minimas": copias, "miniaturas": {"largura": largura, "janela": janela},
           "especificacao": {"video": video, "audio": audio}, "fontes": fontes, "ficha": ficha_limpa(novo.get("ficha")),
           "equipes": equipes_limpas(novo.get("equipes")), "conferir_origem": bool(novo.get("conferir_origem")),
           "virada": virada_ok(novo.get("virada", VIRADA_PADRAO))}
    return out


def ficha_limpa(lista) -> list:
    """Ficha da produção: [{funcao, nome}], na ordem do editor, sem linhas vazias."""
    out = []
    for x in lista or []:
        if not isinstance(x, dict):
            continue
        fn, nm = str(x.get("funcao") or "").strip()[:60], str(x.get("nome") or "").strip()[:160]
        if fn and nm:
            out.append({"funcao": fn, "nome": nm})
    return out


def equipes_limpas(lista) -> list:
    """Equipes criadas na hora de identificar um cartão, além das que já vêm nas fontes."""
    return list(dict.fromkeys(q for q in map(equipe_limpa, lista if isinstance(lista, list) else []) if q))


def acrescentar(cfg: dict, fonte: dict | None = None, equipe: str = "") -> dict:
    """Põe uma fonte ou uma equipe nova no projeto.json, sem mexer no que já existe."""
    p = Path(cfg["_caminho"])
    dados = {k: v for k, v in carregar_projeto(p).items() if not k.startswith("_")}
    if fonte is not None:
        dados["fontes"] = dados["fontes"] + [dict(fonte, id=fonte.get("rolo"))]
    if equipe:
        dados["equipes"] = dados["equipes"] + [equipe]
    dados = validar_projeto(dados, None, set())
    trazer_luts(dados, p.parent)
    salvar_projeto(p, dados)
    return carregar_projeto(p)


def salvar_projeto(caminho: Path, dados: dict) -> None:
    if caminho.exists():
        shutil.copy2(caminho, caminho.with_name(caminho.name + ".anterior"))
    gravar_json(caminho, dados)


def pasta_global() -> Path:
    d = Path.home() / ("Library/Application Support/Descarga" if MAC else ".descarga")
    d.mkdir(parents=True, exist_ok=True)
    return d


def recentes(novo: str | None = None) -> list:
    p = pasta_global() / "recentes.json"
    lista = [x for x in ler_json(p, []) if isinstance(x, str)]
    if novo:
        lista = [novo] + [x for x in lista if x != novo]
        try:
            gravar_json(p, lista[:12])
        except OSError:
            pass
    return [x for x in lista if Path(x).is_file()][:12]


def fonte_por_id(cfg: dict, fid: str) -> dict:
    for f in cfg["fontes"]:
        if f["id"].upper() == fid.upper():
            return f
    raise Falhou(f"fonte '{fid}' não existe no projeto (tem: {', '.join(f['id'] for f in cfg['fontes'])})")


# ───── equipes: duas equipes gravando ao mesmo tempo em lugares diferentes (versão 1.12) ─────
# A equipe é da fonte (CAM A → 1, Som 1 → 1), mas o cartão pode trocar na descarga (a CAM C que anda com uma ou com
# a outra) e fica gravada no rolo. Diária de mais de uma equipe: uma timeline por equipe no Resolve e, nos
# relatórios, um bloco por equipe. Rolo antigo, sem o campo, fica com a equipe da fonte.

def equipe_limpa(v) -> str:
    return re.sub(r"\s+", " ", str(v or "")).strip()[:20]


def origem_equipe(en: dict) -> str:
    """De onde vem a equipe do rolo, nesta ordem: trocada à mão (na descarga ou depois, na tela da diária), gravada
    na descarga, ou a da fonte no projeto. A câmera manda: o som não muda a equipe do cartão de câmera; é cada WAV
    que vai para a timeline da câmera com que casa (equipe_som_clipes, ver equipes_pela_onda)."""
    if "equipe_mao" in en or en.get("equipe_manual"):
        return "manual"
    return "cartao" if "equipe" in en else "fonte"


def equipe_rolo(en: dict, cfg: dict) -> str:
    o = origem_equipe(en)
    if o == "manual":
        return equipe_limpa(en.get("equipe_mao", en.get("equipe")))
    if o == "cartao":
        return equipe_limpa(en.get("equipe"))
    f = next((x for x in cfg.get("fontes", []) if x["id"] == en.get("fonte")), None)
    return equipe_limpa((f or {}).get("equipe"))


def pasta_do_rolo(pasta_dia: Path, d: dict, cfg: dict) -> Path | None:
    """A pasta do cartão no HD, conferida pelos clipes (nome e tamanho), não só pelo nome: se alguém renomeou pastas no
    Finder (A010 que virou A009 e A011 que virou A010), a pasta A010 existe, mas é de outro cartão."""
    en = d["entrada"]
    f = next((x for x in cfg.get("fontes", []) if x["id"] == en["fonte"]), None)
    com_bytes = [c for c in d.get("clipes", []) if c.get("bytes")]
    # só mídia: os arquivos de controle (AVIN0001.BNP…) têm o mesmo nome e tamanho em todo cartão
    prova = [c for c in com_bytes if (c.get("meta") or {}).get("tipo") in ("video", "audio")] or sorted(
        com_bytes, key=lambda c: -c["bytes"])[:3]

    def tem(x: Path, c: dict) -> bool:
        a = x / c["arquivo"]
        return a.is_file() and a.stat().st_size == c["bytes"]

    p = pasta_dia / f["pasta"] / en["rolo"] if f and f.get("pasta") else None
    pelo_nome = [p] if p and p.is_dir() else sorted(
        x for x in pasta_dia.glob(f"*/*/{en['rolo']}") if x.is_dir() and x.parts[-3] != PASTA_REL)
    for x in pelo_nome:
        if not prova or any(tem(x, c) for c in prova):
            return x
    lugares = [pasta_dia / f["pasta"]] if f and f.get("pasta") else [x for x in pasta_dia.glob("*/*") if x.is_dir()]
    melhor = max(((sum(tem(x, c) for c in prova), x) for lugar in lugares if lugar.is_dir()
                  for x in sorted(lugar.iterdir()) if x.is_dir()), key=lambda z: z[0], default=(0, None))
    if melhor[0]:
        return melhor[1]
    return pelo_nome[0] if pelo_nome else None


def rot_equipe(eq: str) -> str:
    return f"Equipe {eq}" if eq else "Sem equipe"


def sufixo_equipe(eq: str) -> str:
    """Final do nome da timeline de uma equipe: _EQ1, _EQ2, _EQBELEM; sem equipe, _SEM-EQUIPE."""
    if not eq:
        return "_SEM-EQUIPE"
    limpo = re.sub(r"[^A-Z0-9]+", "", unicodedata.normalize("NFD", eq).encode("ascii", "ignore").decode().upper())
    return "_EQ" + (limpo or "X")


def ordem_equipes(eqs) -> list:
    """Equipes em ordem natural (1, 2, 10), a sem equipe por último."""
    return sorted(set(eqs), key=lambda e: (not e, [int(t) if t.isdigit() else t.lower()
                                                   for t in re.split(r"(\d+)", e)]))


def por_equipe(rolos: list, cfg: dict) -> list:
    """[(equipe, [rolos])] na ordem das equipes; os rolos mantêm a ordem que vieram."""
    eqs = ordem_equipes(equipe_rolo(d["entrada"], cfg) for d in rolos)
    return [(e, [d for d in rolos if equipe_rolo(d["entrada"], cfg) == e]) for e in eqs]


def raiz_destino(cfg: dict, destino: str) -> Path:
    d = Path(destino).expanduser()
    return d if d.name == cfg["pasta"] else d / cfg["pasta"]


# ───────────────────────────── hashes (hashlib + XXH64) ─────────────────────────────
# XXH64 não está no Python padrão. O código em C abaixo segue a especificação pública do xxHash (XXH64, semente 0,
# resultado em hex como o xxhsum). O app leva o xxh64.dylib compilado (Apple Silicon + Intel) ao lado do descarga.py;
# rodando o .py solto, ele compila na primeira vez com o cc das Command Line Tools.
XXH64_C = r"""
#include <stdint.h>
#include <string.h>
#define P1 0x9E3779B185EBCA87ULL
#define P2 0xC2B2AE3D27D4EB4FULL
#define P3 0x165667B19E3779F9ULL
#define P4 0x85EBCA77C2B2AE63ULL
#define P5 0x27D4EB2F165667C5ULL
typedef struct { uint64_t total, v[4]; unsigned char mem[32]; uint32_t n; } st_t;
static inline uint64_t rotl(uint64_t x, int r) { return (x << r) | (x >> (64 - r)); }
static inline uint64_t le64(const unsigned char *p) { uint64_t x; memcpy(&x, p, 8); return x; }
static inline uint32_t le32(const unsigned char *p) { uint32_t x; memcpy(&x, p, 4); return x; }
static inline uint64_t rnd(uint64_t acc, uint64_t in) { acc += in * P2; acc = rotl(acc, 31); return acc * P1; }
static inline uint64_t merge(uint64_t acc, uint64_t v) { acc ^= rnd(0, v); return acc * P1 + P4; }
int xxh64_tamanho(void) { return (int)sizeof(st_t); }
void xxh64_reset(st_t *s, uint64_t seed) {
  memset(s, 0, sizeof(*s));
  s->v[0] = seed + P1 + P2; s->v[1] = seed + P2; s->v[2] = seed; s->v[3] = seed - P1;
}
void xxh64_update(st_t *s, const unsigned char *p, size_t len) {
  const unsigned char *fim = p + len;
  s->total += len;
  if (s->n + len < 32) { memcpy(s->mem + s->n, p, len); s->n += (uint32_t)len; return; }
  if (s->n) {
    size_t f = 32 - s->n; memcpy(s->mem + s->n, p, f); p += f;
    for (int i = 0; i < 4; i++) s->v[i] = rnd(s->v[i], le64(s->mem + 8 * i));
    s->n = 0;
  }
  uint64_t v0 = s->v[0], v1 = s->v[1], v2 = s->v[2], v3 = s->v[3];
  while (p + 32 <= fim) {
    v0 = rnd(v0, le64(p)); v1 = rnd(v1, le64(p + 8)); v2 = rnd(v2, le64(p + 16)); v3 = rnd(v3, le64(p + 24));
    p += 32;
  }
  s->v[0] = v0; s->v[1] = v1; s->v[2] = v2; s->v[3] = v3;
  if (p < fim) { s->n = (uint32_t)(fim - p); memcpy(s->mem, p, s->n); }
}
uint64_t xxh64_digest(const st_t *s) {
  uint64_t h;
  if (s->total >= 32) {
    h = rotl(s->v[0], 1) + rotl(s->v[1], 7) + rotl(s->v[2], 12) + rotl(s->v[3], 18);
    for (int i = 0; i < 4; i++) h = merge(h, s->v[i]);
  } else h = s->v[2] + P5;
  h += s->total;
  const unsigned char *p = s->mem, *fim = s->mem + s->n;
  while (p + 8 <= fim) { h ^= rnd(0, le64(p)); h = rotl(h, 27) * P1 + P4; p += 8; }
  if (p + 4 <= fim) { h ^= (uint64_t)le32(p) * P1; h = rotl(h, 23) * P2 + P3; p += 4; }
  while (p < fim) { h ^= (*p) * P5; h = rotl(h, 11) * P1; p++; }
  h ^= h >> 33; h *= P2; h ^= h >> 29; h *= P3; h ^= h >> 32;
  return h;
}
"""
_XXH = None


def compilar_xxh64(saida: Path, universal: bool = False) -> Path:
    cc = shutil.which("cc") or shutil.which("clang")
    if not cc:
        raise Falhou("XXH64 precisa do xxh64.dylib (vem dentro do app) ou das Command Line Tools para compilar")
    saida.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        c = Path(tmp) / "xxh64.c"
        c.write_text(XXH64_C)
        arch = ["-arch", "arm64", "-arch", "x86_64"] if universal else []
        r = subprocess.run([cc, "-O3", "-dynamiclib", "-mmacosx-version-min=10.13", *arch, "-o", str(saida), str(c)]
                           if MAC else [cc, "-O3", "-shared", "-fPIC", "-o", str(saida), str(c)],
                           capture_output=True, text=True)
        if r.returncode:
            raise Falhou(f"não consegui compilar o XXH64: {r.stderr.strip()[-300:]}")
    return saida


def _lib_xxh64():
    global _XXH
    if _XXH is None:
        import ctypes
        assin = hashlib.md5(XXH64_C.encode()).hexdigest()[:8]
        cands = [Path(__file__).resolve().with_name("xxh64.dylib"), pasta_global() / f"xxh64-{assin}.dylib"]
        lib = next((c for c in cands if c.exists()), None) or compilar_xxh64(cands[-1])
        L = ctypes.CDLL(str(lib))
        L.xxh64_tamanho.restype = ctypes.c_int
        L.xxh64_reset.argtypes = [ctypes.c_void_p, ctypes.c_uint64]
        L.xxh64_update.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_size_t]
        L.xxh64_digest.argtypes = [ctypes.c_void_p]
        L.xxh64_digest.restype = ctypes.c_uint64
        L._buf = ctypes.create_string_buffer
        _XXH = L
    return _XXH


class XXH64:
    name = "xxh64"

    def __init__(self, dados: bytes = b""):
        self._L = _lib_xxh64()
        self._s = self._L._buf(self._L.xxh64_tamanho())
        self._L.xxh64_reset(self._s, 0)
        if dados:
            self.update(dados)

    def update(self, b) -> None:
        self._L.xxh64_update(self._s, bytes(b) if not isinstance(b, bytes) else b, len(b))

    def hexdigest(self) -> str:
        return f"{self._L.xxh64_digest(self._s):016x}"


def novo_hash(alg: str):
    if alg == "xxh64":
        return XXH64()
    if alg not in HASHES:
        raise Falhou(f"conferência '{alg}' não existe (use {', '.join(HASHES)})")
    return hashlib.new(alg)


@functools.lru_cache(maxsize=None)
def xxh64_ok() -> bool:
    try:
        XXH64(b"x")
        return True
    except Exception:
        return False


# ───────────────────────────── cartão ─────────────────────────────

def listar(origem: Path) -> list:
    """Arquivos do cartão (caminhos relativos), sem lixo de sistema. O que não dá para ler para tudo: pular calado deixaria
    clipe fora da cópia e o cartão liberado."""
    def ilegivel(e: OSError):
        raise Falhou(f"não consigo ler {e.filename} no cartão ({e.strerror}). Não copio nada pela metade: confira o leitor e o cabo. "
                     "NÃO FORMATE este cartão")
    out = []
    for raiz, dirs, arqs in os.walk(origem, onerror=ilegivel):
        dirs[:] = sorted(d for d in dirs if d not in IGNORAR and not d.startswith("."))
        for a in sorted(arqs):
            if a in IGNORAR or a.startswith("."):
                continue
            p = Path(raiz) / a
            try:
                comum = stat.S_ISREG(p.lstat().st_mode)
            except OSError as e:
                ilegivel(e)
            if comum:
                out.append(p.relative_to(origem))
    return out


def impressao(origem: Path, arquivos: list) -> str:
    """Impressão digital do cartão (nomes, tamanhos, datas): reconhece o mesmo cartão descarregado duas vezes."""
    h = hashlib.md5()
    for r in arquivos:
        st = (origem / r).stat()
        h.update(f"{r.as_posix()}\t{st.st_size}\t{int(st.st_mtime)}\n".encode())
    return h.hexdigest()


def raiz_sony(p: Path) -> Path | None:
    """A pasta M4ROOT (XAVC) ou XDROOT (XDCAM) do cartão Sony: na raiz no CFexpress (FX3/FX30/FX6 com cartão
    CFexpress A), dentro de PRIVATE no SD. Nenhuma → None."""
    for r in (p / "M4ROOT", p / "PRIVATE" / "M4ROOT", p / "XDROOT", p / "PRIVATE" / "XDROOT"):
        try:
            if r.is_dir():
                return r
        except OSError:
            pass
    return None


def tipo_volume(p: Path, cfg: dict | None = None) -> str:
    try:
        nomes = {x.name for x in p.iterdir()}
    except OSError:
        return "?"
    if cfg and cfg["pasta"] in nomes:
        return "destino"
    if raiz_sony(p):
        return "camera Sony"
    if "CLIP" in nomes or "Contents" in nomes or "CONTENTS" in nomes:
        return "camera"
    try:
        olhar = [p] + [x for x in p.iterdir() if x.is_dir() and not x.name.startswith(".")][:10]
        for d in olhar:
            for x in list(d.iterdir())[:200]:
                if x.suffix.lower() in EXT_AUDIO:
                    return "som"
                if x.suffix.lower() in EXT_VIDEO:
                    return "camera"
    except OSError:
        pass
    if "DCIM" in nomes:
        return "fotos/celular"
    return "?"


def volumes(cfg: dict) -> list:
    out = []
    base = Path("/Volumes")
    if not base.is_dir():
        return out
    for v in sorted(base.iterdir()):
        try:
            if v.name.startswith((".", "com.apple.")) or os.path.realpath(v) == "/" or not v.is_dir():
                continue
            u = shutil.disk_usage(v)
        except OSError:
            continue
        tipo = tipo_volume(v, cfg)
        if tipo not in ("destino", "camera Sony") and u.total > 6e11:
            tipo = "hd"  # cartão de som ou de câmera sem estrutura conhecida não passa disso: é um HD ou SSD
        item = {"caminho": str(v), "nome": v.name, "tipo": tipo, "total": u.total, "livre": u.free,
                "usado": u.total - u.free}
        if tipo == "camera Sony":
            try:
                rs = raiz_sony(v)
                clip = next((rs / n for n in ("CLIP", "Clip") if (rs / n).is_dir()), rs / "CLIP")
                m = next((RE_LETRA.match(x.name) for x in sorted(clip.iterdir()) if RE_LETRA.match(x.name)), None)
                if m:
                    item["letra"] = m.group(1).upper()
                f = sugerir_fonte(cfg, _modelo_do_volume(str(clip), clip.stat().st_mtime), item.get("letra", ""))
                if f:
                    item["fonte"] = f
            except OSError:
                pass
        out.append(item)
    out.sort(key=lambda x: (x["tipo"] in ("hd", "destino"), x["nome"].lower()))
    return out


# ───────────────────────────── de quem é o cartão ─────────────────────────────

@functools.lru_cache(maxsize=32)
def _modelo_do_volume(clip: str, mtime: float) -> str:
    """O modelo da câmera no primeiro XML da pasta de clipes. A tela pergunta a cada 1,5 s: só relê se a pasta mudar."""
    x = next((x for x in sorted(Path(clip).glob("*M01.XML")) if not x.name.startswith(".")), None)
    return xml_sony(x.with_name(x.name[:-7] + ".MP4")).get("camera", "") if x else ""


def fontes_do_modelo(cfg: dict, modelo: str) -> list:
    """As câmeras do projeto que podem ter gravado com este modelo: pelo nome da fonte (ILME-FX30 → "CAM B · Sony FX30") ou,
    sem nome que sirva, pelo que já entrou no projeto. O número de série não ajuda: a FX30 grava 4294967295."""
    if not modelo:
        return []
    cams = [f for f in cfg["fontes"] if f["tipo"] == "camera"]
    curto = re.sub(r"^IL[MC]E-", "", modelo.strip().upper())
    for nome in dict.fromkeys((curto, re.sub(r"(?<=\d)[A-Z]$", "", curto))):  # FX3A é uma FX3
        achadas = [f for f in cams if re.search(rf"(?<![A-Z0-9]){re.escape(nome)}(?![A-Z0-9])", f["nome"].upper())]
        if achadas:
            return achadas
    antes = {e["fonte"] for e in numeracao(cfg).values() if e.get("camera") == modelo}
    return [f for f in cams if f["id"] in antes]


def sugerir_fonte(cfg: dict, modelo: str, letra: str) -> str | None:
    """A fonte do cartão: a única do modelo; com duas iguais, a da letra do clipe; sem modelo, a da letra."""
    do_modelo = fontes_do_modelo(cfg, modelo)
    if len(do_modelo) == 1:
        return do_modelo[0]["id"]
    return next((f["id"] for f in do_modelo or [f for f in cfg["fontes"] if f["tipo"] == "camera"]
                 if letra and f["rolo"].upper() == letra), None)


RE_LETRA = re.compile(r"^([A-Z])\d{3}[CL]\d{3}", re.I)  # a FX30 também escreve B003L001; só serve para a letra, não para o número
_OLHADOS: dict = {}


def olhar_cartao(org: Path, arquivos: list, imp: str, virada: int) -> dict:
    """O que os clipes dizem do cartão: {modelo, letra, dias: {arquivo: data da diária}, video, audio}. A data sai do XML da
    câmera ou, sem ele, da data do arquivo."""
    if (imp, virada) in _OLHADOS:
        return _OLHADOS[imp, virada]
    modelos, letras, dias, n = Counter(), Counter(), {}, Counter()
    for a in arquivos:
        ext = a.suffix.lower()
        if ext not in EXT_VIDEO | EXT_AUDIO:
            continue
        n["video" if ext in EXT_VIDEO else "audio"] += 1
        x = xml_sony(org / a) if ext in EXT_VIDEO else {}
        if x.get("camera"):
            modelos[x["camera"]] += 1
        if ext in EXT_VIDEO and (m := RE_LETRA.match(a.name)):
            letras[m.group(1).upper()] += 1
        try:
            q = dt.datetime.fromisoformat((x.get("criado") or "")[:19])
        except ValueError:
            q = dt.datetime.fromtimestamp((org / a).stat().st_mtime)
        dias[a.as_posix()] = q.date() - dt.timedelta(days=1) if q.hour < virada else q.date()
    out = {"modelo": modelos.most_common(1)[0][0] if modelos else "", "letra": letras.most_common(1)[0][0] if letras else "",
           "dias": dias, "video": n["video"], "audio": n["audio"]}
    if len(_OLHADOS) > 50:
        _OLHADOS.clear()
    _OLHADOS[imp, virada] = out
    return out


def relatorios_dos_rolos(raizes: list):
    """(HD, diária, caminho, conteúdo) do JSON de cada cartão, em todos os HDs."""
    for r in raizes:
        for dia in sorted(diarias_existentes([r])):
            for j in sorted((r / dia / PASTA_REL).glob("*.json")):
                d = ler_json(j, None)
                if d and "entrada" in d:
                    yield r, dia, j, d


def clipes_conhecidos(raizes: list, imp: str = "", rolo: str = "") -> dict:
    """{(nome, tamanho): {(conferência, hash): cartão}} da mídia já copiada e conferida, menos a deste cartão."""
    out = {}
    for _, _, _, d in relatorios_dos_rolos(raizes):
        en = d["entrada"]
        if en["rolo"] == rolo or (imp and en.get("impressao") == imp):
            continue
        for c in d.get("clipes") or []:
            a = Path(c["arquivo"])
            if c.get("ok") and not fora(c) and a.suffix.lower() in EXT_VIDEO | EXT_AUDIO:
                out.setdefault((a.name.lower(), c["bytes"]), {})[en["alg"], c["hash"]] = en["rolo"]
    return out


def fora(c: dict) -> str:
    """Por que o clipe não entra nos relatórios, no log nem na timeline ("" se entra)."""
    if c.get("retirado"):
        return "retirado: " + c["retirado"]["motivo"]
    return f"repetido do {c['repetido']}" if c.get("repetido") else ""


def fora_txt(clipes: list) -> str:
    """'40 repetidos do B002 · 2 retirados: teste de lente'."""
    return " · ".join(f"{n} {re.sub('^(repetido|retirado)', lambda m: m.group(1) + ('s' if n > 1 else ''), motivo)}"
                      for motivo, n in Counter(fora(c) for c in clipes).most_common())


# ───────────────────────────── diária e rolos ─────────────────────────────

def disco_de(r: Path) -> str:
    """O disco onde a pasta está. shortcut: duas partições do mesmo HD contam como dois discos; perguntar ao diskutil se aparecer."""
    try:
        return str(r.stat().st_dev)
    except OSError:
        return str(r)


def n_discos(raizes: list) -> int:
    """Quantas cópias são de verdade: duas pastas no mesmo disco morrem juntas e contam como uma."""
    return len({disco_de(r) for r in raizes})


def nome_diaria(n: int, data: dt.date) -> str:
    return f"D{n:02d}_{data:%y%m%d}"


def diarias_existentes(raizes: list) -> dict:
    """{nome: (n, data)} de todas as diárias em todos os destinos."""
    out = {}
    for r in raizes:
        if not r.is_dir():
            continue
        for d in r.iterdir():
            m = RE_DIARIA.match(d.name)
            if m and d.is_dir():
                out[d.name] = (int(m.group(1)), m.group(2))
    return out


def diarias_vistas(raizes: list, mem: dict) -> dict:
    """As diárias dos HDs e as que só este Mac conhece (estão em HDs que não estão aqui)."""
    nomes = {e.get("diaria") or "" for e in mem.values()}
    return {**{n: (int(m.group(1)), m.group(2)) for n in nomes if (m := RE_DIARIA.match(n))}, **diarias_existentes(raizes)}


def sugerir_diaria(raizes: list, data: dt.date, mem: dict) -> int:
    ex = diarias_vistas(raizes, mem)
    alvo = f"{data:%y%m%d}"
    for nome, (n, d) in ex.items():
        if d == alvo:
            return n
    return max([n for n, _ in ex.values()], default=0) + 1


def indice_do_hd(r: Path) -> dict:
    """O descargas.json de um HD. Danificado: refeito pelos relatórios dos cartões."""
    p = r / PASTA_INDICE / "descargas.json"
    if json_danificado(p):
        return {"rolos": {d["entrada"]["rolo"]: d["entrada"] for _, _, _, d in relatorios_dos_rolos([r])}}
    return {"rolos": {}, **ler_json(p, {})}


def ler_indice(raizes: list) -> dict:
    """Índice de todos os destinos juntos: {rolo: entrada}. Em conflito, vale a entrada mais recente."""
    rolos = {}
    for r in raizes:
        for rolo, e in indice_do_hd(r)["rolos"].items():
            if rolo not in rolos or e.get("fim", "") > rolos[rolo].get("fim", ""):
                rolos[rolo] = e
    return rolos


def numeracao(cfg: dict) -> dict:
    """{cartão: {fonte, diaria, impressao, fim}} de tudo o que este Mac já viu do projeto. Fica em numeracao.json, ao lado
    do projeto.json: num HD novo a numeração segue, sem precisar dos HDs antigos."""
    return dict(ler_json(Path(cfg["_caminho"]).with_name("numeracao.json"), {}).get(cfg["pasta"], {}))


def guardar_numeracao(cfg: dict, raizes: list, trocados: dict | None = None) -> dict:
    """Junta à numeração do Mac os cartões destes HDs. trocados: {número que deixou de valer: impressão do cartão}."""
    mem = numeracao(cfg)
    antes = dict(mem)
    for k, imp in (trocados or {}).items():
        if k in mem and mem[k].get("impressao") == imp:
            del mem[k]
    for k, e in ler_indice(raizes).items():
        if e.get("status") != "cancelado" and (k not in mem or e.get("fim", "") > mem[k].get("fim", "")):
            mem[k] = {c: e.get(c, "") for c in ("fonte", "diaria", "impressao", "fim")}
            if e.get("camera"):
                mem[k]["camera"] = e["camera"]
    if mem != antes:
        p = Path(cfg["_caminho"]).with_name("numeracao.json")
        try:
            gravar_json(p, {**ler_json(p, {}), cfg["pasta"]: mem})
        except OSError:
            pass  # pasta do projeto só de leitura: vale o que está nos HDs, como antes
    return mem


def pastas_com_numero(raizes: list, fonte: dict, rolo: str) -> list:
    """As pastas desse cartão com algum arquivo dentro, em qualquer diária de qualquer destino."""
    ps = [d / fonte["pasta"] / rolo for r in raizes if r.is_dir() for d in r.iterdir() if RE_DIARIA.match(d.name)]
    return [p for p in ps if p.is_dir() and any(
        x.is_file() and x.name not in IGNORAR and not x.name.endswith(PARCIAL) for x in p.rglob("*"))]


def indice_ocupado(raizes: list, fonte: dict) -> dict:
    """O índice sem as descargas canceladas que não deixaram pasta: elas não prendem o número do cartão."""
    return {k: e for k, e in ler_indice(raizes).items()
            if e.get("status") != "cancelado" or pastas_com_numero(raizes, fonte, k)}


def sugerir_rolo(raizes: list, fonte: dict, mem: dict) -> str:
    pref = fonte["rolo"]
    padrao = re.compile(rf"^{re.escape(pref)}(\d{{3,4}})$")
    maior = 0
    for r in raizes:
        if not r.is_dir():
            continue
        for d in r.iterdir():
            if not RE_DIARIA.match(d.name):
                continue
            pasta = d / fonte["pasta"]
            if pasta.is_dir():
                for x in pasta.iterdir():
                    m = padrao.match(x.name)
                    if m:
                        maior = max(maior, int(m.group(1)))
    for rolo in [*indice_ocupado(raizes, fonte), *mem]:
        m = padrao.match(rolo)
        if m:
            maior = max(maior, int(m.group(1)))
    return f"{pref}{maior + 1:03d}"


RE_REEL = re.compile(r"^([A-Z])(\d{3})C\d{3}", re.I)  # nome Sony "Cam ID + Reel#": A001C001_261207AB.MP4


def rolo_da_camera(raizes: list, fonte: dict, arquivos: list, imp: str, mem: dict) -> tuple:
    """Câmera com nome "Cam ID + Reel#": o rolo do app segue o reel da câmera (A003 → pasta A003). Devolve
    (rolo ou None, avisos, reel ocupado ou None). Se a letra não bate com a fonte, ou o reel já foi usado por outro cartão, não sugere."""
    if fonte.get("tipo") != "camera":
        return None, [], None
    reels = Counter((m.group(1).upper(), m.group(2)) for a in arquivos
                    if Path(a).suffix.lower() in EXT_VIDEO and (m := RE_REEL.match(Path(a).name)))
    if not reels:
        return None, [], None
    (letra, num), _ = reels.most_common(1)[0]
    avisos = []
    if len(reels) > 1:
        avisos.append("Cartão com clipes de mais de um reel (" + ", ".join(l + n for l, n in sorted(reels)) + ").")
    if letra != str(fonte["rolo"]).upper():
        return None, avisos, None  # quem avisa é duvidas_do_cartao
    cand = f"{fonte['rolo']}{num}"
    no_hd = indice_ocupado(raizes, fonte).get(cand)
    e = no_hd or mem.get(cand)
    if (e and e.get("impressao") != imp) or (not no_hd and pastas_com_numero(raizes, fonte, cand)):
        return None, avisos, cand
    return cand, avisos, None


def rolo_a_mao(raizes: list, fonte: dict, rolo: str, diaria: str, arquivos: list, imp: str) -> str:
    """O número de cartão escolhido pelo logger, se estiver livre (ou se for este mesmo cartão, para retomar)."""
    rolo = str(rolo).strip().upper()
    if not re.fullmatch(rf"{re.escape(fonte['rolo'])}\d{{3,4}}", rolo):
        raise Falhou(f"o cartão de {fonte['nome']} tem que ser {fonte['rolo']} e 3 números (ex.: {fonte['rolo']}001)")
    e = indice_ocupado(raizes, fonte).get(rolo)
    if e and e.get("impressao") == imp:
        return rolo
    if e and e.get("status") != "cancelado":
        raise Falhou(f"{rolo} já é outro cartão ({e.get('diaria')}). Se o número dele está errado, acerte em Diária → "
                     "Cartões antes de descarregar este")
    meus = {Path(a).as_posix() for a in arquivos}
    for p in pastas_com_numero(raizes, fonte, rolo):
        if p.parents[len(Path(fonte["pasta"]).parts)].name != diaria or any(
                x.is_file() and x.name != ".DS_Store" and "ascmhl" not in x.parts and not x.name.endswith(PARCIAL)
                and x.relative_to(p).as_posix() not in meus for x in p.rglob("*")):
            raise Falhou(f"a pasta {p} já existe com arquivos de outro cartão. Escolha outro número ou resolva a pasta antes")
    return rolo


def duvidas_do_cartao(cfg: dict, fonte: dict, visto: dict) -> list:
    """O que não bate entre o cartão e a fonte escolhida: cada item precisa do sim do logger para copiar."""
    out = []
    if fonte["tipo"] == "camera" and not visto["video"] and visto["audio"]:
        out.append(f"O cartão só tem som, mas a fonte escolhida é {fonte['nome']}.")
    if fonte["tipo"] == "som" and visto["video"]:
        out.append(f"O cartão tem vídeo, mas a fonte escolhida é {fonte['nome']}.")
    if fonte["tipo"] != "camera":
        return out
    do_modelo = fontes_do_modelo(cfg, visto["modelo"])
    if do_modelo and fonte["id"] not in [f["id"] for f in do_modelo]:
        out.append(f"A câmera deste cartão é {visto['modelo']}, que no projeto é {' ou '.join(f['nome'] for f in do_modelo)}. "
                   f"A fonte escolhida é {fonte['nome']}.")
    letra = visto["letra"]
    dona = next((f for f in cfg["fontes"] if f["tipo"] == "camera" and f["rolo"].upper() == letra), None)
    if letra and dona and dona["id"] != fonte["id"]:
        out.append(f"Os clipes têm a letra {letra}, que no projeto é {dona['nome']}. A fonte escolhida é {fonte['nome']}"
                   + (f", e o modelo ({visto['modelo']}) combina com ela." if do_modelo and not out else "."))
    return out


def planejar(cfg: dict, origem: str, fonte_id: str, destinos: list, data: dt.date | None = None,
             n_diaria: int | None = None, rolo: str | None = None, equipe: str | None = None) -> dict:
    """Tudo o que se sabe antes de copiar: diária, rolo, arquivos, impressão, se o cartão já foi descarregado."""
    fonte = fonte_por_id(cfg, fonte_id)
    org = Path(origem).expanduser()
    if not org.is_dir():
        raise Falhou(f"a origem {org} não existe (o cartão saiu?)")
    if not destinos:
        raise Falhou("escolha pelo menos um destino")
    destinos = list({Path(d).expanduser().resolve(): d for d in destinos}.values())
    raizes = [raiz_destino(cfg, d) for d in destinos]
    for d, r in zip(destinos, raizes):
        if not Path(d).expanduser().is_dir():
            raise Falhou(f"o destino {d} não está montado")
        if org.resolve() == r.resolve() or r.resolve().is_relative_to(org.resolve()):
            raise Falhou(f"o destino {r} está dentro da origem")
        if org.resolve().is_relative_to(r.resolve()):
            raise Falhou(f"a origem está dentro do destino {r}")
    mem = guardar_numeracao(cfg, raizes)
    arquivos = listar(org)
    if not arquivos:
        raise Falhou(f"não há arquivos em {org}")
    imp = impressao(org, arquivos)
    visto = olhar_cartao(org, arquivos, imp, cfg.get("virada", VIRADA_PADRAO))
    confirmar = duvidas_do_cartao(cfg, fonte, visto)
    ja_vistos = clipes_conhecidos(raizes, imp)
    repetidos = {a: next(iter(v.values())) for a in visto["dias"]
                 if (v := ja_vistos.get((Path(a).name.lower(), (org / a).stat().st_size)))}
    dias = Counter(d for a, d in visto["dias"].items() if a not in repetidos) or Counter(visto["dias"].values())
    hoje = hoje_da_diaria(cfg)
    vistas = diarias_vistas(raizes, mem)
    do_cartao = max(dias, default=None)
    if data is None:
        data = do_cartao or hoje
        if not 0 <= (hoje - data).days <= 3 and f"{data:%y%m%d}" not in [d for _, d in vistas.values()]:
            confirmar.append(f"Os clipes são de {data:%d/%m/%Y}, e hoje é {hoje:%d/%m/%Y}. Confira se o relógio da câmera está certo.")
    elif dias and data not in dias:
        confirmar.append(f"Os clipes são de {' e '.join(f'{d:%d/%m/%Y}' for d in sorted(dias))}, mas a data escolhida para a diária "
                         f"é {data:%d/%m/%Y}.")
    n = n_diaria or sugerir_diaria(raizes, data, mem)
    reel, avisos, ocupado = rolo_da_camera(raizes, fonte, arquivos, imp, mem)
    if n_discos([Path(d).expanduser() for d in destinos]) < len(destinos):
        avisos.append("Há destinos no mesmo disco: eles contam como uma cópia só, e o cartão só libera com "
                      f"{pl(cfg['copias_minimas'], 'disco', 'discos diferentes')}.")
    if len(dias) > 1:
        avisos.append("Cartão com material de mais de um dia: " + ", ".join(
            f"{pl(k, 'clipe', 'clipes')} de {d:%d/%m}" for d, k in sorted(dias.items())) + ". Ele fica junto, em uma diária só.")
    if repetidos:
        avisos.append(f"{pl(len(repetidos), 'clipe já veio', 'clipes já vieram')} em outro cartão ("
                      + ", ".join(sorted(set(repetidos.values()))) + "). O cartão é copiado inteiro, e "
                      "os repetidos que conferirem ficam fora dos relatórios e da timeline.")
    no_hd = ler_indice(raizes)
    for r in raizes:
        if json_danificado(r / PASTA_INDICE / "descargas.json"):
            avisos.append(f"O índice do {nome_hd(str(r))} está danificado. Li os cartões pelos relatórios e vou refazê-lo nesta "
                          "descarga. Confira se a lista de cartões está completa e se o HD está bom.")
    if guardados := sorted(Path(cfg["_caminho"]).parent.glob("numeracao_danificado_*.json")):
        avisos.append("A numeração guardada neste Mac estava danificada e foi refeita só com os HDs que estão aqui. Confira o número "
                      f"do cartão. Para este aviso sair, apague {guardados[-1].name} da pasta do projeto.")
    for nome, (k, d) in sorted(vistas.items()):
        if k == n and d != f"{data:%y%m%d}":
            confirmar.append(f"A D{n:02d} já existe com outra data ({nome}). Se é a mesma diária, acerte a data; se não é, mude o "
                             "número.")
    if rolo:
        rolo = rolo_a_mao(raizes, fonte, rolo, nome_diaria(n, data), arquivos, imp)
        if rolo not in no_hd and rolo in mem and mem[rolo].get("impressao") != imp:
            avisos.append(f"O {rolo} já é outro cartão ({mem[rolo].get('diaria')}), em HDs que não estão aqui.")
    else:
        mesmo = next((k for k, e in mem.items() if e.get("impressao") == imp and e.get("fonte") == fonte["id"]
                      and k not in no_hd and not pastas_com_numero(raizes, fonte, k)), None)
        rolo = mesmo or reel or sugerir_rolo(raizes, fonte, mem)
        if mesmo:
            avisos.append(f"Este cartão já foi descarregado como {mesmo} ({mem[mesmo].get('diaria')}) em HDs que não estão "
                          "aqui. Mantive o número.")
        elif not reel and not ocupado:
            so_hd = sugerir_rolo(raizes, fonte, {})
            if rolo != so_hd:
                avisos.append(f"Estes HDs não têm os cartões anteriores desta fonte (sairia {so_hd}). Segui a numeração guardada "
                              f"neste Mac: {rolo}.")
            elif int(rolo[len(fonte["rolo"]):]) == 1:
                avisos.append("É o primeiro cartão desta fonte nestes HDs e neste Mac. Se já houve outro, digite o número em "
                              "Cartão nº.")
        if ocupado:
            e = no_hd.get(ocupado) or mem.get(ocupado) or {}
            if e.get("status") == "cancelado":
                onde = " e ".join(str(x) for x in pastas_com_numero(raizes, fonte, ocupado))
                avisos.append(f"Os clipes são do {ocupado}, mas uma descarga cancelada deixou arquivos nesse número. Vai sair "
                              f"como {rolo}. Para sair como {ocupado}: confira e apague no Finder {onde}, e escolha o "
                              "cartão de novo.")
            else:
                avisos.append(f"Os clipes são do {ocupado}, mas o {ocupado} já é outro cartão"
                              + (f" ({e['diaria']})" if e.get("diaria") else "") + f". Vai sair como {rolo}. Se o número "
                              "antigo está errado, acerte-o em Diária → Cartões; se este cartão tem outro número, digite em "
                              "Cartão nº.")
    ja = [dict(e, rolo=k) for k, e in no_hd.items() if e.get("impressao") == imp]
    if any(e["rolo"] == rolo and e.get("diaria") == nome_diaria(n, data) and e.get("fonte") == fonte["id"] for e in ja):
        confirmar = []  # retomada no mesmo lugar: já foi decidido na primeira vez
    total = sum((org / a).stat().st_size for a in arquivos)
    return {"confirmar": confirmar, "camera": visto["modelo"], "data_clipes": do_cartao.isoformat() if do_cartao else "",
            "fonte_sugerida": sugerir_fonte(cfg, visto["modelo"], visto["letra"]) if fonte["tipo"] == "camera" else None,
            "fonte": fonte, "origem": str(org), "destinos": [str(r) for r in raizes], "diaria": nome_diaria(n, data),
            "n_diaria": n, "data": data.isoformat(), "rolo": rolo, "arquivos": [a.as_posix() for a in arquivos],
            "bytes": total, "impressao": imp, "ja_descarregado": ja, "avisos": avisos,
            "equipe": equipe_limpa(fonte.get("equipe") if equipe is None else equipe),
            "equipe_manual": equipe is not None and equipe_limpa(equipe) != equipe_limpa(fonte.get("equipe"))}


# ───────────────────────────── trabalho (cópia + conferência) ─────────────────────────────

class Trabalho:
    def __init__(self, cfg: dict, plano: dict):
        self.cfg = cfg
        self.plano = plano
        self.alg = cfg["hash"]
        self.lock = threading.Lock()
        self.fase = "preparando"
        self.status = "rodando"  # rodando | ok | falhou | cancelado
        self.msg = ""
        self.arquivo = ""
        self.copia_total = 0
        self.copia_feito = 0
        self.conf_total = 0
        self.conf_feito = 0
        self.t_inicio = time.time()
        self.t_fase = time.time()
        self.cancelar = False
        self.resultado = None
        self.eventos = []
        self.frames_tmp: Path | None = None

    def evento(self, txt: str) -> None:
        with self.lock:
            self.eventos.append(f"{dt.datetime.now():%H:%M:%S}  {txt}")
            self.eventos = self.eventos[-200:]

    def mudar_fase(self, fase: str) -> None:
        with self.lock:
            self.fase = fase
            self.t_fase = time.time()
        self.evento(fase)

    def andou_copia(self, n: int) -> None:
        with self.lock:
            self.copia_feito += n

    def andou_conf(self, n: int) -> None:
        with self.lock:
            self.conf_feito += n

    def para_json(self) -> dict:
        with self.lock:
            dec = max(time.time() - self.t_fase, 0.001)
            if self.fase == "copiando":
                feito, total = self.copia_feito, self.copia_total
            elif self.fase == "conferindo":
                feito, total = self.conf_feito, self.conf_total
            else:
                feito, total = 0, 0
            vel = feito / dec if feito else 0
            p = self.plano
            return {"fase": self.fase, "status": self.status, "msg": self.msg, "arquivo": self.arquivo,
                    "feito": feito, "total": total, "velocidade": vel,
                    "eta": (total - feito) / vel if vel > 0 else None,
                    "decorrido": time.time() - self.t_inicio, "rolo": p["rolo"], "diaria": p["diaria"],
                    "origem": p["origem"], "destinos": p["destinos"], "bytes": p["bytes"],
                    "n_arquivos": len(p["arquivos"]), "resultado": self.resultado, "eventos": self.eventos[-12:]}


def copiar_arquivo(src: Path, alvos: list, alg: str, job: Trabalho) -> tuple:
    """Lê a origem uma vez, calcula o hash e escreve em todos os alvos em paralelo (uma thread por disco).
    Devolve (hash, {alvo: erro ou None}). O arquivo nasce como .descarga-parcial e só ganha o nome no fim."""
    erros = {}
    filas = [queue.Queue(maxsize=4) for _ in alvos]
    temps = [a.with_name(a.name + PARCIAL) for a in alvos]

    def escritor(i: int) -> None:
        f = None
        try:
            temps[i].parent.mkdir(parents=True, exist_ok=True)
            f = open(temps[i], "wb")
            sem_cache(f)
        except OSError as e:
            erros[i] = str(e)
        while True:
            b = filas[i].get()
            if b is None:
                break
            if i in erros:
                continue
            try:
                f.write(b)
            except OSError as e:
                erros[i] = str(e)
        if f:
            try:
                if i not in erros:
                    sincronizar_disco(f)
            except OSError as e:
                erros[i] = str(e)
            finally:
                f.close()

    threads = [threading.Thread(target=escritor, args=(i,), daemon=True) for i in range(len(alvos))]
    for t in threads:
        t.start()
    inteiro = False
    try:
        h = novo_hash(alg)
        st = src.stat()
        with open(src, "rb") as f:
            sem_cache(f)
            while True:
                if job.cancelar:
                    raise Cancelado()
                b = f.read(BLOCO)
                if not b:
                    break
                h.update(b)
                for q in filas:
                    q.put(b)
                job.andou_copia(len(b))
        inteiro = True
    finally:
        for q in filas:
            q.put(None)
        for t in threads:
            t.join()
        if job.cancelar or not inteiro:
            for t in temps:
                try:
                    t.unlink()
                except OSError:
                    pass
    res = {}
    for i, a in enumerate(alvos):
        if i in erros:
            res[a] = erros[i]
            continue
        try:
            os.utime(temps[i], (st.st_atime, st.st_mtime))
            if a.exists():
                raise OSError("o arquivo apareceu no destino durante a cópia")
            os.rename(temps[i], a)
            res[a] = None
        except OSError as e:
            res[a] = str(e)
    return h.hexdigest(), res


def hash_arquivo(p: Path, alg: str, job: Trabalho | None = None) -> str:
    h = novo_hash(alg)
    with open(p, "rb") as f:
        sem_cache(f)
        while True:
            if job and job.cancelar:
                raise Cancelado()
            b = f.read(BLOCO)
            if not b:
                break
            h.update(b)
            if job:
                job.andou_conf(len(b))
    return h.hexdigest()


def executar(job: Trabalho) -> None:
    try:
        _executar(job)
    except Cancelado:
        job.status = "cancelado"
        job.msg = "Cancelado. Os arquivos que já tinham terminado ficaram; os parciais foram apagados. NÃO FORMATE."
        job.evento("cancelado")
        _resultado_final(job, cancelado=True)
    except Exception as e:  # noqa: BLE001
        job.status = "falhou"
        job.msg = str(e) if isinstance(e, Falhou) else f"A descarga parou no meio, com um erro inesperado: {e}. NÃO FORMATE."
        job.evento(f"FALHOU: {e}" if isinstance(e, Falhou) else traceback.format_exc())
        if job.fase != "preparando":  # já tinha começado a copiar: fica no índice, para retomar com o mesmo número
            _resultado_final(job, cancelado=True)
    finally:
        job.fase = "fim"


def _executar(job: Trabalho) -> None:
    p, cfg, alg = job.plano, job.cfg, job.alg
    novo_hash(alg)  # XXH64 sem a biblioteca: para aqui, antes de copiar
    org = Path(p["origem"])
    raizes = [Path(r) for r in p["destinos"]]
    arquivos = [Path(a) for a in p["arquivos"]]
    pasta_rolo_rel = Path(p["diaria"]) / p["fonte"]["pasta"] / p["rolo"]
    job.evento(f"{p['rolo']} → {p['diaria']} · {len(arquivos)} arquivos · {humano(p['bytes'])}")

    # 1. plano por destino: o que copiar, o que já está lá (conferir), o que conflita (para tudo)
    copiar_em = {a: [] for a in arquivos}
    for r in raizes:
        try:
            (r / PASTA_INDICE).mkdir(parents=True, exist_ok=True)
        except OSError as e:
            raise Falhou(f"não consigo escrever em {r}: {e}")
        precisa = 0
        for a in arquivos:
            alvo = r / pasta_rolo_rel / a
            tam = (org / a).stat().st_size
            if alvo.exists():
                if alvo.stat().st_size != tam:
                    raise Falhou(f"{alvo} já existe com outro tamanho. Nada foi copiado. Confira se o rolo está "
                                 f"certo (não sobrescrevo mídia).")
                continue
            copiar_em[a].append(alvo)
            precisa += tam
        livre = shutil.disk_usage(r.parent if not r.exists() else r).free
        if precisa + MARGEM_LIVRE > livre:
            raise Falhou(f"falta espaço em {r.parent}: precisa {humano(precisa)} + 1 GB de folga, tem {humano(livre)}")
        # restos de uma cópia interrompida
        for parc in (r / pasta_rolo_rel).rglob("*" + PARCIAL) if (r / pasta_rolo_rel).exists() else []:
            parc.unlink()

    origem_tb = bool(cfg.get("conferir_origem"))
    tam = {a: (org / a).stat().st_size for a in arquivos}
    # retomada: o que já está em todos os destinos não passa pela cópia. O hash do cartão desses arquivos sai da
    # leitura do cartão na conferência (uma vez só), e cada HD é comparado com ela.
    ja_la = [a for a in arquivos if not copiar_em[a]]
    job.copia_total = sum(tam[a] for a in arquivos if copiar_em[a])
    job.conf_total = sum(tam.values()) * len(raizes) + (sum(tam.values()) if origem_tb else sum(tam[a] for a in ja_la))
    if ja_la:
        job.evento(f"{len(ja_la)} arquivo(s) ({humano(sum(tam[a] for a in ja_la))}) já estavam nos HDs: não são "
                   f"copiados de novo; o cartão é lido uma vez na conferência e cada HD é comparado com ele")

    # 2. cópia (lê o cartão uma vez, escreve em todos)
    job.mudar_fase("copiando")
    hashes = {}
    erros = {a: {} for a in arquivos}
    hash_cartao = {a: threading.Event() for a in ja_la}  # avisa os HDs quando o hash do cartão de um "já lá" sai
    for a in arquivos:
        if not copiar_em[a]:
            continue
        job.arquivo = a.as_posix()
        try:
            hashes[a], res = copiar_arquivo(org / a, copiar_em[a], alg, job)
        except OSError as e:
            raise Falhou(f"A leitura do cartão parou no meio, em {a}: {e.strerror or e}. NÃO FORMATE. O que já foi copiado fica: "
                         "confira o leitor e o cabo, escolha o cartão de novo e use Retomar.")
        for alvo, err in res.items():
            if err:
                erros[a][str(alvo)] = err
                job.evento(f"ERRO ao escrever {alvo}: {err}")

    # 3. conferência: relê cada cópia do disco, em paralelo por destino
    job.mudar_fase("conferindo")
    estado = {a: {} for a in arquivos}

    def conferir_destino(r: Path) -> None:
        try:
            _conferir_destino(r)
        except Cancelado:
            return

    def _conferir_destino(r: Path) -> None:
        for a in arquivos:
            alvo = r / pasta_rolo_rel / a
            if str(alvo) in erros[a]:
                estado[a][str(r)] = "erro na escrita: " + erros[a][str(alvo)]
                job.andou_conf(tam[a])
                continue
            if not alvo.exists():
                estado[a][str(r)] = "faltando"
                job.andou_conf(tam[a])
                continue
            job.arquivo = a.as_posix()
            try:
                hd = hash_arquivo(alvo, alg, job)
            except OSError as e:
                estado[a][str(r)] = f"erro ao ler do HD: {e.strerror or e}"
                job.evento(f"ERRO ao ler {alvo}: {e}")
                continue
            if a in hash_cartao:  # já estava lá: espera a leitura do cartão deste arquivo
                while not hash_cartao[a].wait(0.5):
                    if job.cancelar:
                        return
                if hashes.get(a) is None:
                    estado[a][str(r)] = "sem hash do cartão (erro ao ler o cartão)"
                    continue
            estado[a][str(r)] = "ok" if hd == hashes[a] else f"DIFERENTE ({hd})"
            if hd != hashes[a]:
                job.evento(f"HASH DIFERENTE em {alvo}")

    origem_estado = {}

    def conferir_origem() -> None:
        """Relê o cartão do disco e compara com o hash da cópia: pega leitor, cabo ou cartão que leu errado. Para o
        que já estava nos HDs (retomada), esta leitura é o hash do cartão, e os HDs é que são comparados com ela."""
        try:
            for a in arquivos:
                if job.cancelar:
                    return
                if not origem_tb and a not in hash_cartao:
                    continue
                try:
                    h = hash_arquivo(org / a, alg, job)
                except Cancelado:
                    return
                except OSError as e:
                    origem_estado[a] = f"erro ao reler o cartão: {e}"
                    job.evento(f"ERRO ao reler {a} no cartão: {e}")
                    if a in hash_cartao:
                        hashes[a] = None
                        hash_cartao[a].set()
                    continue
                if a in hash_cartao:
                    hashes[a] = h
                    origem_estado[a] = "ok"  # quem confere são os HDs, comparados com esta leitura
                    hash_cartao[a].set()
                    continue
                origem_estado[a] = "ok" if h == hashes[a] else f"DIFERENTE ({h})"
                if h != hashes[a]:
                    job.evento(f"HASH DIFERENTE AO RELER O CARTÃO: {a}")
        finally:
            for ev in hash_cartao.values():  # nunca deixa um HD esperando para sempre
                ev.set()

    ts = [threading.Thread(target=conferir_destino, args=(r,), daemon=True) for r in raizes]
    if origem_tb or ja_la:
        if origem_tb:
            job.evento("relendo o cartão junto com os HDs (conferência da origem)")
        ts.append(threading.Thread(target=conferir_origem, daemon=True))
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    if job.cancelar:
        raise Cancelado()

    # 4. metadados (na primeira cópia boa, não no cartão: o cartão já pode sair)
    job.mudar_fase("lendo metadados e frames")
    fp, fm = achar_ffprobe(), achar_ffmpeg()
    mini = cfg.get("miniaturas", {})
    fazer_frame = bool(fm) and mini.get("ativo", True)
    curva, falta = curva_da_fonte(p["fonte"], cfg)
    if falta:
        job.evento(f"LUT {falta} não encontrada: frames sem curva")
    job.frames_tmp = Path(tempfile.mkdtemp(prefix="descarga-frames-"))
    nomes_frame = {}
    usados = set()
    for a in arquivos:  # nome do frame = nome do clipe (com sufixo se dois clipes tiverem o mesmo nome)
        if a.suffix.lower() in EXT_VIDEO:
            n, k = a.stem, 2
            while n.lower() in usados:
                n, k = f"{a.stem}_{k}", k + 1
            usados.add(n.lower())
            nomes_frame[a] = n + ".jpg"

    def um_clipe(a: Path) -> dict:
        if job.cancelar:
            raise Cancelado()
        c = {"arquivo": a.as_posix(), "bytes": tam[a], "hash": hashes.get(a) or "ERRO-LEITURA-CARTAO",
             "destinos": estado[a],
             "ok": all(v == "ok" for v in estado[a].values()) and len(estado[a]) == len(raizes)}
        if origem_tb:
            c["origem"] = origem_estado.get(a, "não relido")
            c["ok"] = c["ok"] and c["origem"] == "ok"
        try:
            metadados(a, c)
        except Cancelado:
            raise
        except Exception as e:  # noqa: BLE001  (um clipe estranho não derruba a descarga já conferida)
            c["alertas"] = [*(c.get("alertas") or []), f"não consegui ler os metadados: {type(e).__name__} {e}"]
            job.evento(f"{a}: não consegui ler os metadados: {e!r}")
        return c

    def metadados(a: Path, c: dict) -> None:
        ext = a.suffix.lower()
        boa = next((r for r in raizes if estado[a].get(str(r)) == "ok"), None)
        if fp and boa and ext in EXT_VIDEO | EXT_AUDIO:
            job.arquivo = a.as_posix()
            c["meta"] = sondar(fp, boa / pasta_rolo_rel / a, cfg)
            c["alertas"] = alertas(c["meta"], cfg)
        if fazer_frame and boa and a in nomes_frame and ext not in EXT_RAW and not (c.get("meta") or {}).get("erro"):
            m = c.get("meta") or {}
            saida = job.frames_tmp / nomes_frame[a]
            if miniatura(fm, boa / pasta_rolo_rel / a, m.get("duracao", 0), saida, int(mini.get("largura", 480)),
                         curva, mini.get("janela"), m.get("largura"), m.get("altura")):
                c["frame"] = f"frames/{p['rolo']}/{nomes_frame[a]}"

    with ThreadPoolExecutor(max_workers=4) as ex:
        clipes = list(ex.map(um_clipe, arquivos))

    # 5. relatórios em todos os destinos + índice
    job.mudar_fase("escrevendo relatórios")
    _resultado_final(job, clipes=clipes)


def _resultado_final(job: Trabalho, clipes: list | None = None, cancelado: bool = False) -> None:
    p, cfg = job.plano, job.cfg
    raizes = [Path(r) for r in p["destinos"]]
    clipes = clipes or []
    conhecidos = clipes_conhecidos(raizes, rolo=p["rolo"]) if clipes else {}
    for c in clipes:  # no plano vale nome e tamanho; aqui, o hash
        dono = conhecidos.get((Path(c["arquivo"]).name.lower(), c["bytes"]), {}).get((job.alg, c["hash"]))
        if dono and c["ok"]:
            c["repetido"] = dono
    n_rep = sum(1 for c in clipes if c.get("repetido"))
    ok_por_destino = {str(r): bool(clipes) and all(c["destinos"].get(str(r)) == "ok" for c in clipes) for r in raizes}
    tudo_ok = not cancelado and bool(clipes) and all(c["ok"] for c in clipes)
    copias_boas = n_discos([r for r in raizes if ok_por_destino[str(r)]])
    pode = tudo_ok and copias_boas >= cfg["copias_minimas"]
    ruins = [c for c in clipes if not c["ok"]]
    origem_ruim = [c for c in clipes if c.get("origem") not in (None, "ok")]
    origem_conf = bool(clipes) and all(c.get("origem") == "ok" for c in clipes)
    n_alertas = sum(1 for c in clipes if c.get("alertas"))
    dur = sum((c.get("meta") or {}).get("duracao", 0) for c in clipes
              if Path(c["arquivo"]).suffix.lower() in EXT_VIDEO | EXT_AUDIO)
    entrada = {"rolo": p["rolo"], "fonte": p["fonte"]["id"], "fonte_nome": p["fonte"]["nome"], "diaria": p["diaria"],
               "origem": p["origem"], "volume": Path(p["origem"]).name, "impressao": p["impressao"],
               "arquivos": len(p["arquivos"]), "bytes": p["bytes"], "duracao": dur, "alg": job.alg,
               "inicio": dt.datetime.fromtimestamp(job.t_inicio).strftime("%Y-%m-%d %H:%M:%S"), "fim": agora(),
               "status": "cancelado" if cancelado else ("ok" if tudo_ok else "com erro"),
               "pode_formatar": pode, "copias_boas": copias_boas, "destinos": ok_por_destino,
               "arquivos_com_erro": len(ruins), "clipes_com_alerta": n_alertas, "versao": VERSAO,
               "origem_conferida": origem_conf if cfg.get("conferir_origem") else None,
               "origem_com_erro": len(origem_ruim), "equipe": p.get("equipe", "")}
    if p.get("equipe_manual"):  # trocada no cartão: vale por cima da onda
        entrada["equipe_manual"] = True
    if p.get("camera"):
        entrada["camera"] = p["camera"]
    if p.get("confirmar"):  # só chega aqui com o sim do logger
        entrada["confirmado"] = p["confirmar"]
    if cancelado and job.status == "falhou":
        entrada["interrompido"] = job.msg
    falhas = []
    if clipes:
        for r in raizes:
            if ok_por_destino[str(r)] and not cancelado and not origem_ruim:
                try:
                    m = escrever_mhl(r / p["diaria"] / p["fonte"]["pasta"] / p["rolo"], clipes, job.alg, cfg)
                    if m:
                        entrada.setdefault("mhl", {})[str(r)] = m.name
                except Exception as e:  # noqa: BLE001  (a mídia já está conferida: o índice tem que sair)
                    job.evento(f"não consegui escrever o ASC MHL em {r}: {e}")
        for r in raizes:
            try:
                escrever_relatorios(r, p, entrada, clipes, cfg, job.frames_tmp)
            except Exception as e:  # noqa: BLE001
                falhas.append(f"os relatórios no {nome_hd(str(r))}")
                job.evento(f"não consegui escrever relatórios em {r}: {e}")
    if job.frames_tmp:
        shutil.rmtree(job.frames_tmp, ignore_errors=True)
    velho = ler_indice(raizes).get(p["rolo"])
    for r in raizes:
        if cancelado and velho and velho.get("status") != "cancelado":
            break  # parou ao conferir de novo um cartão já registrado: o registro de antes continua valendo
        try:
            idx = indice_do_hd(r)
            idx["rolos"][p["rolo"]] = entrada
            gravar_json(r / PASTA_INDICE / "descargas.json", idx)
        except OSError as e:
            falhas.append(f"o índice do {nome_hd(str(r))}")
            job.evento(f"não consegui gravar o índice em {r}: {e}")
    guardar_numeracao(cfg, raizes)
    job.resultado = dict(entrada, relatorio=str(raizes[0] / p["diaria"] / PASTA_REL / f"RELATORIO_{p['diaria']}.html"),
                         erros=[{"arquivo": c["arquivo"], "destinos": c["destinos"]} for c in ruins][:50])
    if cancelado:
        return
    if origem_ruim:
        job.status = "falhou"
        job.msg = (f"Ao reler o cartão, {len(origem_ruim)} arquivo(s) deram hash diferente da cópia: o leitor, o cabo "
                   f"ou o cartão leu errado. NÃO FORMATE. Troque o leitor ou o cabo, apague {p['rolo']} nos HDs "
                   f"(nunca apago mídia) e descarregue de novo.")
    elif pode:
        job.status = "ok"
        job.msg = (f"{copias_boas} cópias conferidas{' e cartão relido' if origem_conf else ''}, {len(clipes)} "
                   f"arquivos. PODE FORMATAR o cartão.")
    elif tudo_ok:
        job.status = "ok"
        job.msg = (f"Cópia conferida, mas só em {copias_boas} destino(s); o projeto pede {cfg['copias_minimas']}. "
                   f"NÃO FORMATE ainda.")
    else:
        job.status = "falhou"
        job.msg = (f"{len(ruins)} arquivo(s) não conferem. NÃO FORMATE. Apague no destino só os arquivos da lista "
                   f"(nunca sobrescrevo mídia) e descarregue de novo como {p['rolo']}: o que já confere fica, "
                   f"o que falta é copiado.")
    if falhas:
        job.msg += " Não consegui gravar " + " e ".join(falhas) + ": veja se o HD tem espaço e use Retomar/conferir."
    if n_rep:
        job.msg += (f" {pl(n_rep, 'clipe já estava', 'clipes já estavam')} em outro cartão e "
                    f"{'fica' if n_rep == 1 else 'ficam'} fora dos relatórios e da timeline.")
    job.evento(job.msg)


# ───────────────────────────── metadados ─────────────────────────────

def _pastas_bin() -> list:
    """Pastas extras onde procurar ffmpeg/ffprobe: o Descarga.app passa a pasta do projeto em DESCARGA_BIN."""
    return [d for d in os.environ.get("DESCARGA_BIN", "").split(":") if d]


@functools.lru_cache(maxsize=1)
def achar_ffprobe() -> str | None:
    cands = [shutil.which("ffprobe"), "/opt/homebrew/bin/ffprobe", "/usr/local/bin/ffprobe",
             str(Path(__file__).with_name("ffprobe"))] + [str(Path(d) / "ffprobe") for d in _pastas_bin()]
    kit = Path.home() / "Library/Application Support/ManualDeSobrevivencia"
    if kit.is_dir():
        cands += [str(p) for p in kit.rglob("ffprobe")]
    for c in cands:
        if c and Path(c).is_file() and os.access(c, os.X_OK):
            return c
    return None


@functools.lru_cache(maxsize=1)
def achar_ffmpeg() -> str | None:
    fp = achar_ffprobe()
    cands = [shutil.which("ffmpeg"), "/opt/homebrew/bin/ffmpeg", "/usr/local/bin/ffmpeg",
             str(Path(__file__).with_name("ffmpeg"))] + [str(Path(d) / "ffmpeg") for d in _pastas_bin()] + ([str(Path(fp).with_name("ffmpeg"))] if fp else [])
    for c in cands:
        if c and Path(c).is_file() and os.access(c, os.X_OK):
            return c
    return None


# S-Gamut3.Cine → Rec.709, em luz linear
_SG3C_709 = ((1.6269474, -0.5401385, -0.0868089),
             (-0.1785155, 1.4179409, -0.2394254),
             (-0.0444361, -0.1959199, 1.2403560))


def _slog3_linear(v: float) -> float:
    """Valor RGB 0–1 de vídeo em faixa cheia (a FX3 e a FX30 gravam assim: color_range=pc) → reflectância linear, pela
    fórmula da Sony."""
    return _slog3_code(v * 1023)


def _slog3_legal_linear(v: float) -> float:
    """O mesmo para vídeo em faixa legal, já expandida pelo ffmpeg."""
    return _slog3_code(64 + v * 876)


def _slog3_code(code: float) -> float:
    if code >= 171.2102946929:
        return (10 ** ((code - 420) / 261.5)) * 0.19 - 0.01
    return (code - 95) * 0.01125 / (171.2102946929 - 95)


# Cinema Gamut → Rec.709, em luz linear (calculada pelas primárias; a mesma conta dá a da Sony acima)
_CG_709 = ((1.9238613, -0.7987607, -0.1251006),
           (-0.2043108, 1.4958985, -0.2915877),
           (-0.0236850, -0.4201270, 1.4438120))


def _clog2_linear(v: float) -> float:
    """Canon Log 2, valor RGB 0–1 em faixa cheia (como a Canon grava o MP4 em log) → reflectância linear, pela fórmula
    da Canon (18 % cai em 0,398)."""
    if v < 0.092864125:
        return -(10 ** ((0.092864125 - v) / 0.24136077) - 1) / 87.099375 * 0.9
    return (10 ** ((v - 0.092864125) / 0.24136077) - 1) / 87.099375 * 0.9


# curva da fonte → (para linear, gamut → 709, nome)
CURVAS = {"slog3": (_slog3_linear, _SG3C_709, "S-Log3 SGamut3.Cine"),
          "slog3-legal": (_slog3_legal_linear, _SG3C_709, "S-Log3 SGamut3.Cine, faixa legal"),
          "clog2": (_clog2_linear, _CG_709, "Canon Log 2 Cinema Gamut")}


def curva_do_clipe(arq, curva: str) -> str:
    """A curva da fonte, trocada só quando ela é a da Sony e o clipe é Canon (nome …_CANON ou .CRM): câmera extra que
    entrou numa fonte configurada para outra marca. Vale também para LUT .cube de S-Log3 (pelo nome do arquivo); outra
    LUT e 'nenhuma' ficam como estão."""
    a = Path(arq)
    if (curva == "slog3" or re.search(r"s-?log3", Path(curva).name, re.I)) and (a.suffix.lower() in EXT_RAW or a.stem.upper().endswith("_CANON")):
        return "clog2"
    if curva == "slog3" and _quadro(str(a))[0]:
        return "slog3-legal"
    return curva


_QUADRO = {}  # arquivo → (gravado em faixa legal?, câmera virada 90°?): o sondar anota, a miniatura usa


def _quadro(arq: str) -> tuple:
    fp = achar_ffprobe()
    if arq not in _QUADRO and fp:
        sondar(fp, Path(arq), {})
    return _QUADRO.get(arq, (False, False))


def _para_709(x: float) -> float:
    """Linear de cena → Rec.709 de exibição. Os altos são comprimidos aos poucos e só chegam ao branco 5 pontos acima do
    cinza médio, perto da LC-709 da Sony (até a 1.16 já era branco 3 pontos acima, e os frames estouravam)."""
    x = max(x, 0.0)
    x = min(1.15 * x / (x + 0.936), 1.0)
    return 4.5 * x if x < 0.018 else 1.099 * x ** 0.45 - 0.099


@functools.lru_cache(maxsize=4)
def lut_curva(curva: str) -> str | None:
    """Gera (uma vez por sessão) um .cube 33³ para a curva pedida (S-Log3 ou Canon Log 2 → Rec.709 aproximado). Serve
    para miniatura, não para cor."""
    if curva.lower().endswith(".cube"):
        return curva
    if curva not in CURVAS:
        return None
    linear, gamut, nome = CURVAS[curva]
    n = 33
    linhas = [f'TITLE "descarga {nome} para Rec709 (aproximado)"', f"LUT_3D_SIZE {n}"]
    for b in range(n):
        for g in range(n):
            for r in range(n):  # no .cube o vermelho varia mais rápido
                lin = [linear(r / (n - 1)), linear(g / (n - 1)), linear(b / (n - 1))]
                out = [_para_709(sum(m * x for m, x in zip(lin_m, lin))) for lin_m in gamut]
                linhas.append(" ".join(f"{min(max(o, 0.0), 1.0):.6f}" for o in out))
    caminho = Path(tempfile.gettempdir()) / f"descarga_{curva}_709.cube"
    tmp = caminho.with_name(f"{caminho.name}.{os.getpid()}-{threading.get_ident()}")
    tmp.write_text("\n".join(linhas) + "\n")
    os.replace(tmp, caminho)  # quatro clipes ao mesmo tempo: o ffmpeg de um não pode ler a LUT que outro está gravando
    return str(caminho)


# LUTs que o DaVinci Resolve instala: só as que levam o log de uma câmera para Rec.709. Looks de filme, HDR, ACES e
# conversões para outro log ou para linear ficam de fora. A escolhida é copiada para a pasta do projeto ao salvar: o
# projeto continua abrindo em Mac sem Resolve.
PASTA_LUTS_RESOLVE = Path("/Library/Application Support/Blackmagic Design/DaVinci Resolve/LUT")
LUT_RESOLVE = "resolve:"
_LUT_MARCAS = {"Sony": "Sony", "Canon": "Canon", "Arri": "ARRI", "Blackmagic Design": "Blackmagic", "DJI": "DJI",
               "Fujifilm": "Fujifilm", "Leica": "Leica", "Nikon": "Nikon", "Olympus": "Olympus", "Panasonic": "Panasonic",
               "RED": "RED", "Samsung": "Samsung"}
_LUT_709 = re.compile(r"rec[._ ]?709|bt[._ ]?709|v-709|LC-709|Cine\+709|Film to (Extended )?Video", re.I)
_LUT_FORA = re.compile(r"SLog2-709|2020|sRGB|linear|HLG|\bPQ\b", re.I)


def luts_resolve() -> list:
    out = []
    for pasta, marca in _LUT_MARCAS.items():
        try:
            nomes = sorted(x.name for x in (PASTA_LUTS_RESOLVE / pasta).glob("*.cube"))
        except OSError:
            continue
        out += [{"id": f"{LUT_RESOLVE}{pasta}/{n}", "marca": marca, "nome": Path(n).stem} for n in nomes
                if _LUT_709.search(n) and not _LUT_FORA.search(n)
                and (marca != "Blackmagic" or re.search(r"v4|Gen 5", n))]  # só a geração atual de cada câmera
    return out


def trazer_luts(dados: dict, pasta: Path) -> None:
    """Troca cada curva 'resolve:…' pela cópia da LUT na pasta do projeto."""
    validas = {x["id"] for x in luts_resolve()}
    for f in dados["fontes"]:
        c = f.get("curva", "")
        if not c.startswith(LUT_RESOLVE):
            continue
        if c not in validas:
            raise Falhou(f"fonte {f['nome']}: não achei a LUT {c[len(LUT_RESOLVE):]} no DaVinci Resolve desta máquina")
        de = PASTA_LUTS_RESOLVE / c[len(LUT_RESOLVE):]
        para = pasta / de.name
        try:
            if not para.exists():
                shutil.copyfile(de, para)
            elif para.read_bytes() != de.read_bytes():
                raise Falhou(f"já existe outra LUT chamada {de.name} na pasta do projeto: renomeie a sua e salve de novo")
        except OSError as e:
            raise Falhou(f"não consegui copiar a LUT {de.name} para {pasta}: {e}")
        f["curva"] = de.name


def curva_da_fonte(fonte: dict, cfg: dict) -> tuple[str, str | None]:
    """A curva de exibição da fonte ('nenhuma', 'slog3', 'clog2' ou o caminho da LUT .cube) e, se a LUT sumiu, o caminho dela."""
    curva = fonte.get("curva") or cfg.get("miniaturas", {}).get("curva") or "nenhuma"
    if curva.lower().endswith(".cube"):  # LUT de set: caminho absoluto ou ao lado do projeto.json
        cp = Path(curva).expanduser()
        curva = str(cp if cp.is_absolute() else Path(cfg["_caminho"]).parent / cp)
        if not Path(curva).is_file():
            return "nenhuma", curva
    return curva, None


def miniatura(fm: str, arq: Path, duracao: float, saida: Path, largura: int, curva: str,
              janela: float | None, w: int | None, h: int | None, t: float | None = None, q: int = 4,
              curva_de: Path | None = None) -> bool:
    """Um frame do meio do clipe (ou do instante t), em JPEG, já na janela do projeto (ex.: 2:1) e com a curva de
    exibição. curva_de: o clipe de onde veio a imagem, quando arq é um still tirado dele."""
    filtros = []
    if w and h and (h > w or _quadro(str(arq))[1]):  # câmera em pé: o quadro inteiro, com preto dos lados
        alt = int(round(largura / (float(janela) if janela else 16 / 9) / 2)) * 2
        filtros += [f"scale=-2:{alt}", f"pad={largura}:{alt}:(ow-iw)/2:0"]
    else:
        if janela and w and h and w / h < float(janela) - 0.01:
            alt = min(h, int(round(w / float(janela) / 2)) * 2)
            filtros.append(f"crop={w}:{alt}")
        filtros.append(f"scale={largura}:-2")
    lut = lut_curva(curva_do_clipe(curva_de or arq, curva))
    if lut:
        filtros.append("lut3d=file='" + lut.replace("'", "\\'") + "'")
    if t is None:
        t = max(duracao / 2, 0) if duracao else 0
    try:
        r = subprocess.run([fm, "-v", "error", "-y", *(["-ss", f"{t:.4f}"] if t > 0 else []), "-i", str(arq), "-frames:v", "1",
                            "-vf", ",".join(filtros), "-q:v", str(q), str(saida)],
                           capture_output=True, text=True, timeout=120)
    except (OSError, subprocess.SubprocessError):
        return False
    return r.returncode == 0 and saida.exists() and saida.stat().st_size > 0


def fps_num(s: str | None) -> Fraction | None:
    try:
        f = Fraction(s)
        return f if f > 0 else None
    except (TypeError, ValueError, ZeroDivisionError):
        return None


def fps_txt(f: Fraction | None) -> str:
    if not f:
        return ""
    v = float(f)
    return (f"{v:.3f}".rstrip("0").rstrip(".")).replace(".", ",")


def tc_de_frames(fr: int, base: int) -> str:
    fr = max(fr, 0)
    return f"{fr // (3600 * base) % 24:02d}:{fr // (60 * base) % 60:02d}:{fr // base % 60:02d}:{fr % base:02d}"


def frames_de_tc(tc: str, base: int) -> int | None:
    m = re.match(r"^(\d{1,2})[:;](\d{2})[:;](\d{2})[:;.](\d{2})$", tc or "")
    if not m:
        return None
    h, mi, s, f = map(int, m.groups())
    return ((h * 60 + mi) * 60 + s) * base + f


def sondar(fp: str, arq: Path, cfg: dict) -> dict:
    try:
        r = subprocess.run([fp, "-v", "error", "-show_format", "-show_streams", "-of", "json", str(arq)],
                           capture_output=True, text=True, timeout=120)
        d = json.loads(r.stdout or "{}")
    except (OSError, ValueError, subprocess.SubprocessError) as e:
        return {"erro": str(e)}
    fmt = d.get("format", {})
    sts = d.get("streams", [])
    v = next((s for s in sts if s.get("codec_type") == "video" and s.get("disposition", {}).get("attached_pic") != 1),
             None)
    a = next((s for s in sts if s.get("codec_type") == "audio"), None)
    m = {"duracao": float(fmt.get("duration") or 0)}
    tc = (fmt.get("tags") or {}).get("timecode")
    for s in sts:
        tc = tc or (s.get("tags") or {}).get("timecode")
    proj_fps = fps_num(str(cfg.get("especificacao", {}).get("video", {}).get("fps", "24")))
    if v:
        _QUADRO[str(arq)] = (v.get("color_range") == "tv", any(
            abs(int(x.get("rotation") or 0)) in (90, 270) for x in v.get("side_data_list") or []))
        f = fps_num(v.get("r_frame_rate")) or fps_num(v.get("avg_frame_rate"))
        m.update({"tipo": "video", "codec": v.get("codec_name"), "perfil": v.get("profile"),
                  "largura": v.get("width"), "altura": v.get("height"), "pix_fmt": v.get("pix_fmt"),
                  "fps": f"{f.numerator}/{f.denominator}" if f else None, "fps_txt": fps_txt(f),
                  "audio_canais": a.get("channels") if a else 0})
        base = round(float(f)) if f else 24
    elif a:
        m.update({"tipo": "audio", "codec": a.get("codec_name"), "taxa": int(a.get("sample_rate") or 0),
                  "canais": a.get("channels"),
                  "bits": int(a.get("bits_per_raw_sample") or a.get("bits_per_sample") or 0) or None})
        base = round(float(proj_fps)) if proj_fps else 24
        tr = (fmt.get("tags") or {}).get("time_reference")
        if not tc and tr and m["taxa"]:
            tc = tc_de_frames(round(int(tr) / m["taxa"] * base), base)
        tags = fmt.get("tags") or {}
        cena = tags.get("comment") or tags.get("description") or ""
        if cena:
            m["nota_gravador"] = cena[:200]
    else:
        return {"erro": "o ffprobe não reconheceu imagem nem som (arquivo corrompido ou formato desconhecido)",
                "duracao": m["duracao"]}
    if tc:
        m["tc_in"] = tc
        fi = frames_de_tc(tc, base)
        if fi is not None:
            m["tc_out"] = tc_de_frames(fi + round(m["duracao"] * base), base)
    return m


def alertas(m: dict, cfg: dict) -> list:
    esp = cfg.get("especificacao", {})
    out = []
    if m.get("erro"):
        return [f"ffprobe: {m['erro']}"]
    if m.get("tipo") == "video":
        ev = esp.get("video", {})
        if ev.get("fps") and m.get("fps") and fps_num(m["fps"]) != fps_num(str(ev["fps"])):
            out.append(f"fps {m['fps_txt']} (projeto {fps_txt(fps_num(str(ev['fps'])))})")
        if ev.get("largura") and m.get("largura") and (m["largura"], m["altura"]) != (ev["largura"], ev["altura"]):
            out.append(f"{m['largura']}x{m['altura']} (projeto {ev['largura']}x{ev['altura']})")
        if ev.get("pix_fmt") and m.get("pix_fmt") and m["pix_fmt"] != ev["pix_fmt"]:
            out.append(f"{m['pix_fmt']} (projeto {ev['pix_fmt']})")
        if ev.get("audio_obrigatorio") and not m.get("audio_canais"):
            out.append("sem áudio de câmera (guia para sync)")
        if not m.get("tc_in"):
            out.append("sem timecode")
    elif m.get("tipo") == "audio":
        ea = esp.get("audio", {})
        if ea.get("taxa") and m.get("taxa") and m["taxa"] != ea["taxa"]:
            out.append(f"{m['taxa']} Hz (projeto {ea['taxa']})")
        if ea.get("bits") and m.get("bits") and m["bits"] != ea["bits"]:
            out.append(f"{m['bits']} bits (projeto {ea['bits']})")
        elif ea.get("codec") and m.get("codec") and m["codec"] != ea["codec"]:  # pcm_f32le = 32 float, pcm_s24le = 24
            out.append(f"{m['codec']} (projeto {ea['codec']})")
        if not m.get("tc_in"):
            out.append("sem timecode")
    if m.get("duracao", 1) < 1:
        out.append("clipe com menos de 1 s")
    return out


# ───────────────────────────── relatórios ─────────────────────────────

def escrever_relatorios(r: Path, p: dict, entrada: dict, clipes: list, cfg: dict,
                        frames_tmp: Path | None = None) -> None:
    pasta = r / p["diaria"] / PASTA_REL
    pasta.mkdir(parents=True, exist_ok=True)
    if frames_tmp:
        for c in clipes:
            if c.get("frame") and (frames_tmp / Path(c["frame"]).name).exists():
                (pasta / c["frame"]).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(frames_tmp / Path(c["frame"]).name, pasta / c["frame"])
    rolo = p["rolo"]
    prefixo = (Path(p["fonte"]["pasta"]) / rolo).as_posix()
    # .md5/.sha1/.sha256/.sha512/.xxh64: formato do md5sum/shasum/xxhsum ("hash  caminho"), caminhos relativos à
    # pasta da diária (cd D01_xxx && md5sum -c 00_RELATORIOS/A001.md5; xxhsum -c 00_RELATORIOS/A001.xxh64)
    with open(pasta / f"{rolo}.{entrada['alg']}", "w", encoding="utf-8") as f:
        for c in clipes:
            f.write(f"{c['hash']}  {prefixo}/{c['arquivo']}\n")
    gravar_json(pasta / f"{rolo}.json", {"entrada": entrada, "clipes": clipes, "projeto": cfg["projeto"]})
    midia = [c for c in clipes if c.get("meta") and not fora(c)]
    with open(pasta / f"{rolo}_tecnico.csv", "w", encoding="utf-8-sig", newline="") as f:
        w = csv.writer(f)
        w.writerow(["Rolo", "Arquivo", "Caminho", "Bytes", "Duração (s)", "TC in", "TC out", "fps", "Resolução",
                    "Codec", "Perfil", "Pix fmt", "Áudio", "Conferido", "Alertas", entrada["alg"].upper(), "Cartão relido"])
        for c in clipes:
            m = c.get("meta") or {}
            w.writerow([rolo, Path(c["arquivo"]).name, f"{prefixo}/{c['arquivo']}", c["bytes"],
                        f"{m.get('duracao', 0):.2f}" if m else "", m.get("tc_in", ""), m.get("tc_out", ""),
                        m.get("fps_txt", ""), f"{m['largura']}x{m['altura']}" if m.get("largura") else "",
                        m.get("codec", ""), m.get("perfil", ""), m.get("pix_fmt", ""),
                        (f"{m.get('taxa')} Hz {m.get('bits') or ''} bits {m.get('canais')} canais"
                         if m.get("tipo") == "audio" else (f"{m.get('audio_canais')} canais"
                                                           if m.get("tipo") == "video" else "")),
                        "sim" if c["ok"] else "NÃO", "; ".join(c.get("alertas", []) + ([fora(c)] if fora(c) else [])), c["hash"],
                        {None: "", "ok": "ok"}.get(c.get("origem"), c.get("origem", ""))])
    # planilha do logger: criada uma vez e NUNCA sobrescrita (o logger escreve nela)
    log = pasta / f"LOG_{rolo}.csv"
    if midia and not log.exists():
        with open(log, "w", encoding="utf-8-sig", newline="") as f:
            w = csv.writer(f)
            w.writerow(["File Name", "Reel Name", "Start TC", "End TC", "Duration", "Scene", "Shot", "Take",
                        "Good Take", "Description", "Keywords", "Comments"])
            for c in midia:
                m = c["meta"]
                w.writerow([Path(c["arquivo"]).name, rolo, m.get("tc_in", ""), m.get("tc_out", ""),
                            duracao_txt(m.get("duracao", 0)), "", "", "", "", "", "", "; ".join(c.get("alertas", []))])
    gerar_relatorio_diaria(pasta, p["diaria"], cfg)


def ler_log(p: Path) -> dict:
    """A planilha do logger depois de editada: {nome do arquivo em minúsculas: linha}. Aceita o que o Numbers e o
    Excel gravam (UTF-8, Windows-1252, Mac Roman; vírgula, ponto e vírgula ou tabulação)."""
    if not p.exists():
        return {}
    dados = p.read_bytes()
    for enc in ("utf-8-sig", "cp1252", "mac_roman"):
        try:
            txt = dados.decode(enc)
            break
        except UnicodeDecodeError:
            continue
    else:
        return {}
    prim = txt.splitlines()[0] if txt else ""
    delim = max((",", ";", "\t"), key=prim.count)
    out = {}
    for row in csv.DictReader(io.StringIO(txt), delimiter=delim):
        nome = (row.get("File Name") or "").strip()
        if nome:
            out[nome.lower()] = {k.strip(): (v or "").strip() for k, v in row.items() if k}
    return out


def _notas(row: dict, alertas_txt: str) -> str:
    e = html.escape
    if not row:
        return ""
    cab = " · ".join(f"{rot} {e(row[k])}" for rot, k in (("Cena", "Scene"), ("Plano", "Shot"), ("Take", "Take"))
                     if row.get(k))
    if row.get("Good Take", "").lower() not in ("", "0", "false", "não", "nao", "n"):
        cab = (cab + " " if cab else "") + "★"
    partes = [f"<b>{cab}</b>"] if cab else []
    if row.get("Description"):
        partes.append(e(row["Description"]))
    if row.get("Keywords"):
        partes.append(f"<i>{e(row['Keywords'])}</i>")
    if row.get("Comments") and row["Comments"] != alertas_txt:
        partes.append(f"<span class=mu>{e(row['Comments'])}</span>")
    return "<br>".join(partes)


def gerar_relatorio_diaria(pasta: Path, diaria: str, cfg: dict) -> Path:
    rolos = rolos_da_pasta(pasta)
    info = ler_info_diaria([pasta])
    e = html.escape
    tot_b = sum(d["entrada"]["bytes"] for d in rolos)
    linhas = []
    for d in rolos:
        en = d["entrada"]
        st = "ok" if en["pode_formatar"] else ("aviso" if en["status"] == "ok" else "erro")
        txt = "PODE FORMATAR" if en["pode_formatar"] else ("conferido, poucas cópias" if en["status"] == "ok"
                                                           else en["status"].upper())
        linhas.append(f"<tr><td><b>{e(en['rolo'])}</b></td><td>{e(en['fonte_nome'])}</td><td>{e(en['volume'])}</td>"
                      f"<td class=n>{en['arquivos']}</td><td class=n>{humano(en['bytes'])}</td>"
                      f"<td class=n>{duracao_txt(en.get('duracao', 0))}</td><td>{e(en['inicio'][11:16])}–"
                      f"{e(en['fim'][11:16])}</td><td class=n>{en['copias_boas']}</td>"
                      f"<td class='{st}'>{txt}</td><td class=n>{en.get('clipes_com_alerta', 0) or ''}</td></tr>")
    blocos = []
    for d in rolos:
        en = d["entrada"]
        dests = "".join(f"<li>{e(k)}: {'conferido' if v else 'COM ERRO'}</li>" for k, v in en["destinos"].items())
        log = ler_log(pasta / f"LOG_{en['rolo']}.csv")
        com_frame = any(c.get("frame") and (pasta / c["frame"]).exists() for c in d["clipes"])
        trs = []
        for c in d["clipes"]:
            m = c.get("meta")
            if not m and c["ok"]:
                continue
            m = m or {}
            nome = Path(c["arquivo"]).name
            al = "; ".join(c.get("alertas", []))
            fr = c.get("frame")
            img = (f"<img src='{e(fr)}' loading=lazy alt=''>" if fr and (pasta / fr).exists() else "")
            tecnico = " · ".join(x for x in (
                m.get("fps_txt") and m["fps_txt"] + " fps", m.get("taxa") and f"{m['taxa']} Hz",
                m.get("largura") and f"{m['largura']}x{m['altura']}", m.get("codec")) if x)
            trs.append(
                f"<tr class='{'' if c['ok'] else 'erro'}'>{f'<td class=fr>{img}</td>' if com_frame else ''}"
                f"<td><b>{e(nome)}</b><br><span class=tc>{e(m.get('tc_in', ''))} – {e(m.get('tc_out', ''))}</span>"
                f"<br>{duracao_txt(m.get('duracao', 0)) if m else ''}<br><span class=mu>{e(tecnico)}</span></td>"
                f"<td>{_notas(log.get(nome.lower(), {}), al)}</td>"
                f"<td>{'ok' if c['ok'] else 'NÃO CONFERE'}</td><td class='al'>{e(al)}</td></tr>")
        blocos.append(f"<h2>{e(en['rolo'])} · {e(en['fonte_nome'])}</h2><p class=meta>cartão <b>{e(en['volume'])}"
                      f"</b> · {en['arquivos']} arquivos · {humano(en['bytes'])} · {en['alg'].upper()}"
                      f"{' + cartão relido' if en.get('origem_conferida') else (' · CARTÃO NÃO CONFERE' if en.get('origem_com_erro') else '')} · "
                      f"{e(en['inicio'])} → {e(en['fim'][11:])}</p><ul class=meta>{dests}</ul>"
                      f"{'<p class=meta>Fora da conta: ' + e(fora_txt(d['fora'])) + '</p>' if d.get('fora') else ''}"
                      f"<table class='clipes{'' if com_frame else ' sem'}'><tr>{'<th>Frame</th>' if com_frame else ''}"
                      f"<th>Clipe</th><th>Notas do log</th><th>Cópias</th>"
                      f"<th>Alertas</th></tr>{''.join(trs)}</table>")
    cab_tab = ("<table><tr><th>Rolo</th><th>Fonte</th><th>Cartão</th><th>Arq.</th><th>Tamanho</th><th>Duração</th>"
               "<th>Hora</th><th>Cópias</th><th>Situação</th><th>Alertas</th></tr>")
    grupos = por_equipe(rolos, cfg)
    if len(grupos) > 1:  # um bloco por equipe: a tabela dos cartões dela e os clipes, rolo a rolo
        idx = {id(d): i for i, d in enumerate(rolos)}
        corpo = ""
        for eq, rs in grupos:
            qi = info_equipe(info, eq)
            corpo += (f"<h2 class=eqh>{e(rot_equipe(eq))}{' · ' + e(qi['locacao']) if qi.get('locacao') else ''}</h2>"
                      + (f"<p class=meta>Nota: {e(qi['nota'])}</p>" if qi.get("nota") else "")
                      + cab_tab + "".join(linhas[idx[id(d)]] for d in rs) + "</table>"
                      + "".join(blocos[idx[id(d)]] for d in rs))
    else:
        corpo = cab_tab + "".join(linhas) + "</table>" + "".join(blocos)
    pares = [(x["funcao"], x["nome"]) for x in cfg.get("ficha", [])] + [
        (rot, info[k]) for rot, k in (("Locação", "locacao"), ("Equipe", "equipe")) if info.get(k)]
    cab_info = (("<p class=meta>" + " · ".join(f"{e(a)}: <b>{e(b)}</b>" for a, b in pares) + "</p>") if pares else "") + (
        f"<p class=meta>Nota do logger: {e(info['nota'])}</p>" if info.get("nota") else "")
    doc = f"""<!DOCTYPE html><html lang=pt-BR><meta charset=utf-8><title>{e(cfg['projeto'])} · {e(diaria)}</title>
<style>body{{font:13px/1.4 -apple-system,Helvetica,sans-serif;margin:32px;color:#111}}h1{{font-size:22px;margin:0}}
h2{{font-size:15px;margin:28px 0 4px}}.meta{{color:#555;margin:2px 0}}ul.meta{{padding-left:18px}}
table{{border-collapse:collapse;width:100%;margin-top:8px}}th,td{{border-bottom:1px solid #ddd;padding:4px 6px;
text-align:left;vertical-align:top}}th{{background:#f3f3f3}}.n{{text-align:right;font-variant-numeric:tabular-nums}}
.ok{{color:#0a7a2f;font-weight:600}}.aviso{{color:#a86b00;font-weight:600}}.erro,.erro td{{color:#b00020;
font-weight:600}}.al{{color:#a86b00}}.mu{{color:#666}}.tc{{font-variant-numeric:tabular-nums}}
td.fr{{width:220px}}td.fr img{{width:210px;display:block;border-radius:3px;background:#000}}
table.clipes td:nth-child(2){{width:190px}}table.clipes td:nth-child(4){{width:60px}}
table.sem td:nth-child(1){{width:190px}}table.sem td:nth-child(3){{width:60px}}
tr{{break-inside:avoid}}@media print{{body{{margin:12mm}}h2{{break-after:avoid}}}}
h2.eqh{{font-size:19px;margin:36px 0 6px;border-bottom:2px solid #111;padding-bottom:3px}}</style>
<h1>{e(cfg['projeto'])} · {e(diaria)}</h1><p class=meta>{e(cfg.get('producao', ''))} · {e(data_txt(diaria))} ·
relatório de descarga · gerado {agora()} · {len(rolos)} cartões · {humano(tot_b)}</p>{cab_info}
{corpo}</html>"""
    saida = pasta / f"RELATORIO_{diaria}.html"
    saida.write_text(doc, encoding="utf-8")
    (pasta / f"RESUMO_{diaria}.html").write_text(resumo_html(resumo_dados(rolos, diaria, cfg, info)), encoding="utf-8")
    return saida


def refazer_relatorios(cfg: dict, raizes: list) -> dict:
    """Leva a planilha de log mais recente de cada rolo para todos os destinos (o logger preenche em qualquer HD) e
    refaz o relatório de cada diária. Só mexe em LOG_*.csv e RELATORIO_*.html, nunca em mídia."""
    copiados, feitos = [], []
    dias = sorted({x.name for r in raizes for x in r.iterdir() if RE_DIARIA.match(x.name) and (x / PASTA_REL).is_dir()})
    for dia in dias:
        pastas = [r / dia / PASTA_REL for r in raizes if (r / dia / PASTA_REL).is_dir()]
        for nome in sorted({lg.name for pz in pastas for lg in pz.glob("LOG_*.csv")}):
            versoes = [pz / nome for pz in pastas if (pz / nome).exists()]
            nova = max(versoes, key=lambda x: x.stat().st_mtime)
            for pz in pastas:
                alvo = pz / nome
                if alvo != nova and (not alvo.exists() or alvo.read_bytes() != nova.read_bytes()):
                    shutil.copy2(nova, alvo)
                    copiados.append(f"{nome} → {alvo.parents[2].parent.name}")
        for pz in pastas:
            gerar_relatorio_diaria(pz, dia, cfg)
            feitos.append(f"{pz.parents[2].name}/{dia}")
    return {"feitos": feitos, "copiados": copiados}


# ───────────────────────────── dados da diária (locação, equipe, nota) ─────────────────────────────

INFO_DIARIA = "DIARIA.json"
CAMPOS_DIARIA = {"locacao": 200, "equipe": 200, "nota": 4000}


def ler_info_diaria(pastas_rel: list) -> dict:
    """A versão mais nova do DIARIA.json entre as cópias de 00_RELATORIOS da diária (uma por HD)."""
    infos = [ler_json(pz / INFO_DIARIA, None) for pz in pastas_rel]
    infos = [x for x in infos if isinstance(x, dict)]
    return max(infos, key=lambda x: x.get("atualizado", ""), default={})


def salvar_info_diaria(pastas_rel: list, dados: dict) -> dict:
    info = {k: str(dados.get(k) or "").strip()[:n] for k, n in CAMPOS_DIARIA.items()}
    eqs = dados.get("equipes")
    if isinstance(eqs, dict):  # locação e nota de cada equipe, quando a diária tem mais de uma
        info["equipes"] = {}
        for k, v in eqs.items():
            if isinstance(v, dict):
                x = {c: str(v.get(c) or "").strip()[:CAMPOS_DIARIA[c]] for c in ("locacao", "nota")}
                if any(x.values()):
                    info["equipes"][equipe_limpa(k)] = x
    info["atualizado"] = agora()
    for pz in pastas_rel:
        gravar_json(pz / INFO_DIARIA, info)
    return info


def info_equipe(info: dict, eq: str) -> dict:
    return (info.get("equipes") or {}).get(eq) or {}


def data_da_diaria(diaria: str) -> dt.date | None:
    m = RE_DIARIA.match(diaria)
    try:
        return dt.datetime.strptime(m.group(2), "%y%m%d").date() if m else None
    except ValueError:
        return None


DIAS_SEMANA = ("segunda", "terça", "quarta", "quinta", "sexta", "sábado", "domingo")


def data_txt(diaria: str) -> str:
    d = data_da_diaria(diaria)
    return f"{DIAS_SEMANA[d.weekday()]}, {d:%d/%m/%Y}" if d else ""


# ───────────────────────────── ASC MHL (o padrão que a pós confere) ─────────────────────────────
# Uma pasta ascmhl/ na raiz de cada rolo, em cada HD: o .mhl da geração (XML urn:ASC:MHL:v2.0) e a cadeia
# ascmhl_chain.xml com o C4 de cada .mhl. Segue o esquema oficial (github.com/ascmitc/mhl, xsd/). Só para os hashes
# que o ASC MHL aceita.

MHL_ALGS = ("xxh64", "md5", "sha1")
MHL_NS = "urn:ASC:MHL:v2.0"
MHL_DIR_NS = "urn:ASC:MHL:DIRECTORY:v2.0"
_B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def c4_id(dados: bytes) -> str:
    """ID C4 (SMPTE ST 2114): SHA-512 em base 58, com prefixo c4 e 90 caracteres."""
    n = int.from_bytes(hashlib.sha512(dados).digest(), "big")
    s = ""
    while n:
        n, r = divmod(n, 58)
        s = _B58[r] + s
    return "c4" + s.rjust(88, "1")


def _iso(t: float | dt.datetime, micro: bool = False) -> str:
    d = t if isinstance(t, dt.datetime) else dt.datetime.fromtimestamp(t)
    return d.astimezone().isoformat(timespec="microseconds" if micro else "seconds")


def _mhl_anteriores(pasta: Path, alg: str) -> tuple:
    """(próximo número da geração, {caminho: hash} das gerações anteriores no mesmo algoritmo)."""
    seqs, hashes = [], {}
    cadeia = pasta / "ascmhl_chain.xml"
    if cadeia.exists():
        try:
            for hl in ET.parse(cadeia).getroot().iter(f"{{{MHL_DIR_NS}}}hashlist"):
                seqs.append(int(hl.get("sequencenr") or 0))
        except (ET.ParseError, ValueError) as e:
            raise Falhou(f"não consegui ler {cadeia}: {e}")
    for mhl in sorted(pasta.glob("*.mhl")):
        m = re.match(r"^(\d{4})_", mhl.name)
        if m:
            seqs.append(int(m.group(1)))
        try:
            raiz = ET.parse(mhl).getroot()
        except ET.ParseError:
            continue
        for h in raiz.iter(f"{{{MHL_NS}}}hash"):
            caminho, valor = h.find(f"{{{MHL_NS}}}path"), h.find(f"{{{MHL_NS}}}{alg}")
            if caminho is not None and valor is not None and valor.get("action") != "failed":
                hashes[caminho.text] = (valor.text or "").strip()
    return max(seqs, default=0) + 1, hashes


def escrever_mhl(raiz_rolo: Path, clipes: list, alg: str, cfg: dict) -> Path | None:
    """Nova geração ASC MHL na raiz do rolo, com os arquivos conferidos neste HD. Devolve o .mhl escrito."""
    if alg not in MHL_ALGS or not clipes:
        return None
    e = html.escape
    pasta = raiz_rolo / "ascmhl"
    pasta.mkdir(exist_ok=True)
    seq, antes = _mhl_anteriores(pasta, alg)
    agora_dt = dt.datetime.now().astimezone()
    nome = f"{seq:04d}_{raiz_rolo.name}_{agora_dt.astimezone(dt.timezone.utc):%Y-%m-%d_%H%M%S}Z.mhl"
    autores = "".join(f'\n    <author role="{e(x["funcao"])}">{e(x["nome"])}</author>' for x in cfg.get("ficha", [])
                      if x["funcao"].lower() in ("logger", "dit", "data manager", "data wrangler"))
    linhas = []
    for c in clipes:
        arq = raiz_rolo / c["arquivo"]
        st = arq.stat()
        acao = "original" if c["arquivo"] not in antes else ("verified" if antes[c["arquivo"]] == c["hash"] else "failed")
        linhas.append(f'    <hash>\n      <path size="{st.st_size}" lastmodificationdate="{_iso(st.st_mtime)}">'
                      f'{e(c["arquivo"])}</path>\n      <{alg} action="{acao}" hashdate="{_iso(agora_dt, True)}">'
                      f'{c["hash"]}</{alg}>\n    </hash>')
    xml = (f'<?xml version="1.0" encoding="UTF-8"?>\n<hashlist version="2.0" xmlns="{MHL_NS}">\n'
           f'  <creatorinfo>\n    <creationdate>{_iso(agora_dt)}</creationdate>\n'
           f'    <hostname>{e(socket.gethostname().split(".")[0])}</hostname>\n'
           f'    <tool version="{VERSAO}">Descarga</tool>{autores}\n'
           f'    <comment>{e(cfg["projeto"])} · {e(raiz_rolo.name)}</comment>\n  </creatorinfo>\n'
           f'  <processinfo>\n    <process>transfer</process>\n    <ignore>\n'
           + "".join(f"      <pattern>{x}</pattern>\n" for x in (".DS_Store", "ascmhl", "ascmhl/"))
           + "    </ignore>\n  </processinfo>\n  <hashes>\n" + "\n".join(linhas) + "\n  </hashes>\n</hashlist>\n")
    dados = xml.encode("utf-8")
    (pasta / nome).write_bytes(dados)
    cadeia = pasta / "ascmhl_chain.xml"
    velho = cadeia.read_text(encoding="utf-8") if cadeia.exists() else ""
    item = f'  <hashlist sequencenr="{seq}">\n    <path>{e(nome)}</path>\n    <c4>{c4_id(dados)}</c4>\n  </hashlist>\n'
    if "</ascmhldirectory>" in velho:
        novo = velho.replace("</ascmhldirectory>", item + "</ascmhldirectory>")
    else:
        novo = (f'<?xml version="1.0" encoding="UTF-8"?>\n<ascmhldirectory xmlns="{MHL_DIR_NS}">\n{item}'
                f'</ascmhldirectory>\n')
    cadeia.write_text(novo, encoding="utf-8")
    return pasta / nome


# ───────────────────────────── resumo da diária (para a equipe: HTML, PDF e texto) ─────────────────────────────

def rolos_da_pasta(pasta: Path) -> list:
    rolos = []
    for j in sorted(pasta.glob("*.json")):
        d = ler_json(j, None)
        if d and "entrada" in d:
            for c in d.get("clipes") or []:  # frame tirado depois da descarga (RAW pelo Resolve, clipe que falhou)
                if not c.get("frame") and Path(c["arquivo"]).suffix.lower() in EXT_RAW | EXT_VIDEO:
                    fr = f"frames/{d['entrada']['rolo']}/{Path(c['arquivo']).stem}.jpg"
                    if (pasta / fr).is_file():
                        c["frame"] = fr
            saem = [c for c in d.get("clipes") or [] if fora(c)]
            if saem:  # repetido de outro cartão ou retirado de propósito: nenhum relatório nem timeline conta
                en = d["entrada"]
                d["fora"] = saem
                d["clipes"] = [c for c in d["clipes"] if not fora(c)]
                d["entrada"] = {**en, "arquivos": en["arquivos"] - len(saem), "bytes": en["bytes"] - sum(c["bytes"] for c in saem),
                                "duracao": max(0, (en.get("duracao") or 0) - sum((c.get("meta") or {}).get("duracao", 0) for c in saem))}
            rolos.append(d)
    rolos.sort(key=lambda d: (d["entrada"]["fonte"], d["entrada"]["rolo"]))
    return rolos


def copia_completa(pastas_rel: list) -> tuple:
    """(a cópia de 00_RELATORIOS com mais rolos, os rolos dela)."""
    return max(((pz, rolos_da_pasta(pz)) for pz in pastas_rel), key=lambda x: len(x[1]))


def publicar(base: Path, pastas_rel: list, nome: str, doc: str, pdf: bool) -> list:
    """Grava <nome>.html em todas as cópias; com pdf, imprime uma vez (em base) e copia. Devolve os PDFs."""
    for pz in pastas_rel:
        (pz / f"{nome}.html").write_text(doc, encoding="utf-8")
    if not pdf:
        return []
    html_para_pdf(base / f"{nome}.html", base / f"{nome}.pdf")
    for pz in pastas_rel:
        if pz != base:
            shutil.copyfile(base / f"{nome}.pdf", pz / f"{nome}.pdf")
    return [str(pz / f"{nome}.pdf") for pz in pastas_rel]


def nome_hd(destino: str) -> str:
    """/Volumes/HD-01/PROJETO → HD-01; outra pasta → o último nome antes do projeto."""
    pt = Path(destino).parts
    return pt[2] if len(pt) > 2 and pt[1] == "Volumes" else Path(destino).parent.name or destino


def _tipo_rolo(d: dict, cfg: dict) -> str:
    f = next((x for x in cfg.get("fontes", []) if x["id"] == d["entrada"]["fonte"]), None)
    if f:
        return f["tipo"]
    exts = {Path(c["arquivo"]).suffix.lower() for c in d["clipes"]}
    return "camera" if exts & EXT_VIDEO else ("som" if exts & EXT_AUDIO else "outro")


def _formato(m: dict) -> str:
    if m.get("tipo") == "video" and m.get("largura"):
        return " · ".join(x for x in (f"{m['largura']}x{m['altura']}", m.get("fps_txt") and m["fps_txt"] + " fps",
                                      m.get("codec")) if x)
    if m.get("tipo") == "audio" and m.get("taxa"):
        bits = "32 float" if m.get("codec") == "pcm_f32le" else (m.get("bits") or "")
        return f"{m['taxa'] / 1000:g} kHz · {bits} bits · {m.get('canais')} canais".replace(" ·  bits", "")
    return ""


def _agregar(rolos: list, cfg: dict) -> dict:
    """Clipes, horas e GB por tipo e por fonte, as descargas, alertas e erros de um conjunto de rolos."""
    tipos = {t: {"rolos": 0, "clipes": 0, "duracao": 0.0, "bytes": 0} for t in ("camera", "som", "outro")}
    fontes, descargas, alertas, erros, hds, algs = {}, [], [], [], [], set()
    for d in rolos:
        en, cl = d["entrada"], d["clipes"]
        t = _tipo_rolo(d, cfg)
        midia = [c for c in cl if (c.get("meta") or {}).get("tipo") in ("video", "audio")]
        n_clipes = len(midia) if midia else len(cl)
        for alvo in (tipos[t], fontes.setdefault(en["fonte_nome"], {"tipo": t, "rolos": [], "clipes": 0, "duracao": 0.0,
                                                                     "bytes": 0, "formatos": Counter()})):
            alvo["clipes"] += n_clipes
            alvo["duracao"] += en.get("duracao", 0) or 0
            alvo["bytes"] += en["bytes"]
        tipos[t]["rolos"] += 1
        fontes[en["fonte_nome"]]["rolos"].append(en["rolo"])
        for c in midia:
            f = _formato(c["meta"])
            if f:
                fontes[en["fonte_nome"]]["formatos"][f] += 1
        for k, ok in en["destinos"].items():
            if nome_hd(k) not in hds:
                hds.append(nome_hd(k))
        algs.add(en["alg"])
        descargas.append({"rolo": en["rolo"], "fonte": en["fonte_nome"], "cartao": en["volume"],
                          "hora": f"{en['inicio'][11:16]}–{en['fim'][11:16]}", "arquivos": en["arquivos"],
                          "bytes": en["bytes"], "duracao": en.get("duracao", 0),
                          "hds": [(nome_hd(k), bool(v)) for k, v in en["destinos"].items()],
                          "alg": en["alg"].upper() + (" + origem" if en.get("origem_conferida") else ""),
                          "copias": en["copias_boas"], "pode": en["pode_formatar"],
                          "status": en["status"], "equipe": equipe_rolo(en, cfg)})
        for c in cl:
            if c.get("alertas"):
                alertas.append((en["rolo"], Path(c["arquivo"]).name, "; ".join(c["alertas"])))
            if not c["ok"]:
                erros.append((en["rolo"], Path(c["arquivo"]).name + (" (cartão relido com hash diferente)"
                                                                      if c.get("origem") not in (None, "ok") else "")))
    return {"tipos": tipos, "fontes": fontes, "descargas": descargas, "alertas": alertas, "erros": erros, "hds": hds,
            "algs": algs}


def resumo_dados(rolos: list, diaria: str, cfg: dict, info: dict) -> dict:
    """Os números da diária a partir dos rolos de uma cópia de 00_RELATORIOS (rolos_da_pasta). Com mais de uma equipe, os
    mesmos números também por equipe (em "equipes")."""
    G = _agregar(rolos, cfg)
    grupos = por_equipe(rolos, cfg)
    equipes = [{"equipe": eq, "rot": rot_equipe(eq), **info_equipe(info, eq), **_agregar(rs, cfg)}
               for eq, rs in grupos] if len(grupos) > 1 else []
    return {"projeto": cfg["projeto"], "producao": cfg.get("producao", ""), "diaria": diaria,
            "data": data_txt(diaria), "ficha": cfg.get("ficha", []), "info": info, "tipos": G["tipos"],
            "fontes": G["fontes"], "descargas": G["descargas"], "alertas": G["alertas"], "erros": G["erros"],
            "hds": G["hds"], "algs": sorted(a.upper() for a in G["algs"]),
            "tudo_ok": bool(rolos) and all(x["pode"] for x in G["descargas"]),
            "minimo": cfg.get("copias_minimas", 2), "equipes": equipes}


def pl(n: int, um: str, varios: str) -> str:
    return f"{n} {um if n == 1 else varios}"


def _rot_tipo(t: str) -> str:
    return {"camera": "Câmeras", "som": "Som direto", "outro": "Outros"}[t]


def resumo_html(R: dict) -> str:
    e = html.escape
    info = R["info"]
    n_dia = R["diaria"].split("_")[0]
    ficha = "".join(f"<div><span>{e(x['funcao'])}</span>{e(x['nome'])}</div>" for x in R["ficha"])
    ficha_fim = ""
    if len(R["ficha"]) > 12:  # equipe grande vai para o fim: a primeira página é do que foi copiado
        ficha, ficha_fim = "", f"<h2>Ficha da produção</h2><div class=ficha>{ficha}</div>"
    for rot, k in (("Locação", "locacao"), ("Equipe", "equipe")):
        if info.get(k):
            ficha += f"<div><span>{rot}</span>{e(info[k])}</div>"
    nota = (f"<div class=nota><h2>Nota do logger</h2><p>{'<br>'.join(e(x) for x in info['nota'].splitlines())}</p>"
            f"</div>") if info.get("nota") else ""
    cards = "".join(
        f"<div class=card><h3>{_rot_tipo(t)}</h3><b>{v['clipes']}</b> "
        f"{('clipe' if v['clipes'] == 1 else 'clipes') if t != 'outro' else ('arquivo' if v['clipes'] == 1 else 'arquivos')}"
        f"<br>{duracao_txt(v['duracao']) if v['duracao'] else '—'} · {humano(v['bytes'])}<br>"
        f"<span>{pl(v['rolos'], 'cartão', 'cartões')}</span></div>" for t, v in R["tipos"].items() if v["rolos"])
    if R["descargas"]:
        selo = ("<div class='selo ok'>Tudo copiado e conferido em " + str(min(x["copias"] for x in R["descargas"]))
                + " HDs (" + e(", ".join(R["hds"])) + ")"
                + (", cartões relidos" if all(x["alg"].endswith("+ origem") for x in R["descargas"]) else "")
                + " · " + e("/".join(R["algs"])) + "</div>") if R["tudo_ok"] \
            else "<div class='selo erro'>ATENÇÃO: há cartão sem as cópias conferidas. Não formatar esses cartões.</div>"
    else:
        selo = "<div class='selo aviso'>Nenhum cartão descarregado nesta diária.</div>"
    def tab_fontes(fs: dict) -> str:
        linhas = "".join(
            f"<tr><td><b>{e(n)}</b></td><td>{e(', '.join(v['rolos']))}</td><td class=n>{v['clipes']}</td>"
            f"<td class=n>{duracao_txt(v['duracao']) if v['duracao'] else '—'}</td><td class=n>{humano(v['bytes'])}</td>"
            f"<td>{e(' / '.join(f for f, _ in v['formatos'].most_common(2)))}</td></tr>" for n, v in fs.items())
        return ("<table><tr><th>Fonte</th><th>Rolos</th><th>Clipes</th><th>Duração</th><th>Tamanho</th><th>Formato</th>"
                f"</tr>{linhas}</table>") if linhas else ""

    def tab_desc(ds: list) -> str:
        linhas = "".join(
            f"<tr><td><b>{e(x['rolo'])}</b></td><td>{e(x['fonte'])}</td><td>{e(x['cartao'])}</td><td>{e(x['hora'])}</td>"
            f"<td class=n>{x['arquivos']}</td><td class=n>{humano(x['bytes'])}</td>"
            f"<td>{', '.join(e(h) if ok else '<span class=erro>' + e(h) + ' (erro)</span>' for h, ok in x['hds'])}</td>"
            f"<td>{e(x['alg'])}</td><td class='{'ok' if x['pode'] else 'erro'}'>"
            f"{'conferido' if x['pode'] else ('poucas cópias' if x['status'] == 'ok' else x['status'].upper())}</td></tr>"
            for x in ds)
        return ("<table><tr><th>Rolo</th><th>Fonte</th><th>Cartão</th><th>Hora</th><th>Arq.</th><th>Tamanho</th>"
                f"<th>HDs</th><th>Hash</th><th>Situação</th></tr>{linhas}</table>") if linhas else ""

    if R.get("equipes"):  # um bloco por equipe, cada uma com a locação, a nota, as fontes e as descargas dela
        corpo = ""
        for q in R["equipes"]:
            numeros = " · ".join(
                f"{_rot_tipo(t)}: {pl(v['clipes'], 'clipe', 'clipes') if t != 'outro' else pl(v['clipes'], 'arquivo', 'arquivos')}"
                + (f", {duracao_txt(v['duracao'])}" if v["duracao"] else "") + f", {humano(v['bytes'])}"
                for t, v in q["tipos"].items() if v["rolos"])
            nq = (f"<div class=nota><p>{'<br>'.join(e(x) for x in q['nota'].splitlines())}</p></div>"
                  if q.get("nota") else "")
            corpo += (f"<section class=eq><h2 class=eqh>{e(q['rot'])}"
                      f"{' · ' + e(q['locacao']) if q.get('locacao') else ''}</h2><p class=eqn>{e(numeros)}</p>{nq}"
                      f"{tab_fontes(q['fontes'])}<div style='height:6px'></div>{tab_desc(q['descargas'])}</section>")
    else:
        corpo = (f"<h2>Por câmera e gravador</h2>{tab_fontes(R['fontes'])}" if R["fontes"] else "") + (
            f"<h2>Descargas</h2>{tab_desc(R['descargas'])}" if R["descargas"] else "")
    als = ""
    if R["alertas"] or R["erros"]:
        itens = [f"<li class=erro><b>{e(r)}</b> {e(a)}: não confere</li>" for r, a in R["erros"][:20]]
        itens += [f"<li><b>{e(r)}</b> {e(a)}: {e(t)}</li>" for r, a, t in R["alertas"][:40]]
        resto = len(R["alertas"]) - 40
        als = (f"<h2>Alertas</h2><ul class=al>{''.join(itens)}</ul>"
               + (f"<p class=mu>… e mais {resto}. Lista completa no relatório da montagem.</p>" if resto > 0 else ""))
    return f"""<!DOCTYPE html><html lang=pt-BR><meta charset=utf-8>
<title>{e(R['projeto'])} · {e(R['diaria'])} · resumo</title><style>
@page{{size:A4;margin:12mm}}*{{box-sizing:border-box}}body{{font:11px/1.4 -apple-system,"Helvetica Neue",Helvetica,
Arial,sans-serif;color:#111;margin:0 auto;max-width:186mm;padding:8px}}
header{{display:flex;justify-content:space-between;align-items:flex-end;border-bottom:2px solid #111;padding-bottom:6px}}
h1{{font-size:20px;margin:0}}header .d{{text-align:right;font-size:13px}}header .d b{{font-size:22px;display:block}}
.prod{{color:#555;margin-top:2px}}h2{{font-size:12px;text-transform:uppercase;letter-spacing:.06em;margin:16px 0 6px;
color:#333}}.ficha{{display:grid;grid-template-columns:repeat(3,1fr);gap:4px 14px;margin-top:10px}}
.ficha span{{display:block;color:#777;font-size:9px;text-transform:uppercase;letter-spacing:.05em}}
.selo{{margin:12px 0 0;padding:7px 10px;border-radius:4px;font-weight:600}}.selo.ok{{background:#e6f4ea;color:#0a5c25}}
.selo.erro{{background:#fde8ea;color:#9b0016}}.selo.aviso{{background:#fff4dc;color:#7a5200}}
.cards{{display:flex;gap:10px;margin-top:10px}}.card{{flex:1;border:1px solid #ddd;border-radius:5px;padding:8px 10px}}
.card h3{{margin:0 0 4px;font-size:10px;text-transform:uppercase;color:#666;letter-spacing:.05em}}
.card b{{font-size:20px}}.card span{{color:#777}}table{{border-collapse:collapse;width:100%}}
th,td{{border-bottom:1px solid #e2e2e2;padding:3px 5px;text-align:left;vertical-align:top}}th{{background:#f3f3f3;
font-size:10px}}.n{{text-align:right;font-variant-numeric:tabular-nums;white-space:nowrap}}.ok{{color:#0a7a2f;
font-weight:600}}.erro{{color:#b00020;font-weight:600}}.mu{{color:#777}}.nota p{{margin:0;padding:8px 10px;
background:#f6f6f6;border-left:3px solid #111}}ul.al{{margin:0;padding-left:16px;color:#7a5200}}
footer{{margin-top:18px;color:#888;font-size:9px;border-top:1px solid #ddd;padding-top:4px}}
tr,.card,.nota{{break-inside:avoid}}h2{{break-after:avoid}}
h2.eqh{{font-size:14px;text-transform:none;letter-spacing:0;color:#111;border-bottom:1px solid #111;padding-bottom:2px;
margin-top:20px}}.eqn{{margin:0 0 6px;color:#444}}.eq .nota p{{margin-bottom:6px}}.eq table{{break-inside:avoid}}</style>
<header><div><h1>{e(R['projeto'])}</h1><div class=prod>{e(R['producao'])}</div></div>
<div class=d><b>{e(n_dia)}</b>{e(R['data'])}</div></header>
<div class=ficha>{ficha}</div>{selo}<div class=cards>{cards}</div>{nota}
{corpo}
{als}{ficha_fim}<footer>{e(R['diaria'])} · gerado em {dt.datetime.now():%d/%m/%Y %H:%M} pelo Descarga {VERSAO} · o relatório
completo (frames, TC, notas do log) está em 00_RELATORIOS/RELATORIO_{e(R['diaria'])}.html nos HDs</footer></html>"""


def resumo_texto(R: dict) -> str:
    """O mesmo resumo em texto, pronto para colar no WhatsApp."""
    info = R["info"]
    ls = [f"*{R['projeto']} · {R['diaria'].split('_')[0]} · {R['data']}*"]
    extra = " · ".join(f"{rot}: {info[k]}" for rot, k in (("Locação", "locacao"), ("Equipe", "equipe")) if info.get(k))
    if extra:
        ls.append(extra)
    ls.append("")
    for t, v in R["tipos"].items():
        if v["rolos"] and not R.get("equipes"):
            dur = f" · {duracao_txt(v['duracao'])}" if v["duracao"] else ""
            ls.append(f"{_rot_tipo(t)}: {pl(v['rolos'], 'cartão', 'cartões')} · "
                      f"{pl(v['clipes'], 'clipe', 'clipes') if t != 'outro' else pl(v['clipes'], 'arquivo', 'arquivos')}"
                      f"{dur} · {humano(v['bytes'])}")
    if not R["descargas"]:
        ls.append("Nenhum cartão descarregado.")
    elif R["tudo_ok"]:
        ls.append(f"✅ Tudo copiado e conferido em {min(x['copias'] for x in R['descargas'])} HDs "
                  f"({', '.join(R['hds'])})"
                  f"{', cartões relidos' if all(x['alg'].endswith('+ origem') for x in R['descargas']) else ''}"
                  f" · {'/'.join(R['algs'])}")
    else:
        ruins = [x["rolo"] for x in R["descargas"] if not x["pode"]]
        ls.append(f"⚠️ Sem as cópias conferidas: {', '.join(ruins)}. NÃO formatar esses cartões.")
    if R["alertas"]:
        ls.append(f"⚠️ {pl(len(R['alertas']), 'clipe', 'clipes')} com alerta de especificação (detalhes no PDF)")
    if info.get("nota"):
        ls += ["", info["nota"]]
    for q in R.get("equipes") or []:  # uma parte por equipe
        ls += ["", f"*{q['rot']}*" + (f" · {q['locacao']}" if q.get("locacao") else "")]
        for t, v in q["tipos"].items():
            if v["rolos"]:
                ls.append(f"{_rot_tipo(t)}: {pl(v['rolos'], 'cartão', 'cartões')} · "
                          f"{pl(v['clipes'], 'clipe', 'clipes') if t != 'outro' else pl(v['clipes'], 'arquivo', 'arquivos')}"
                          + (f" · {duracao_txt(v['duracao'])}" if v["duracao"] else "") + f" · {humano(v['bytes'])}")
        if q.get("nota"):
            ls.append(q["nota"])
    return "\n".join(ls)


def achar_chrome() -> str | None:
    cands = ["/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
             "/Applications/Chromium.app/Contents/MacOS/Chromium",
             "/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge",
             "/Applications/Brave Browser.app/Contents/MacOS/Brave Browser",
             shutil.which("google-chrome"), shutil.which("chromium"), shutil.which("chromium-browser")]
    return next((c for c in cands if c and os.access(c, os.X_OK)), None)


def html_para_pdf(html_p: Path, pdf_p: Path, limite: float = 90) -> None:
    """Imprime o HTML em PDF com o Chrome sem janela. Perfil temporário e chaveiro desligado (senão o Chrome pode
    ficar esperando o "Chrome Safe Storage", como aconteceu no Air); não mexe no Chrome do usuário."""
    chrome = achar_chrome()
    if not chrome:
        raise Falhou("não achei o Google Chrome para gerar o PDF. Abra o RESUMO_*.html e use Arquivo > Imprimir > "
                     "Salvar como PDF")
    perfil = Path(tempfile.mkdtemp(prefix="descarga-chrome-"))
    saida = perfil / "resumo.pdf"
    cmd = [chrome, "--headless", "--disable-gpu", "--no-first-run", "--no-default-browser-check",
           "--disable-extensions", "--disable-sync", "--use-mock-keychain", "--password-store=basic",
           f"--user-data-dir={perfil}", "--no-pdf-header-footer", "--print-to-pdf-no-header",
           f"--print-to-pdf={saida}", html_p.resolve().as_uri()]
    pr = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)

    def pronto() -> bool:
        try:
            d = saida.read_bytes()
        except OSError:
            return False
        return d.startswith(b"%PDF") and b"%%EOF" in d[-1024:]

    try:
        fim = time.time() + limite
        while time.time() < fim and pr.poll() is None and not pronto():
            time.sleep(0.25)
        if pr.poll() is None and pronto():
            time.sleep(0.5)  # dá tempo de o Chrome sair sozinho
        ok = pronto()
        if ok:
            shutil.copyfile(saida, pdf_p)
    finally:
        for sinal, espera in ((15, 3.0), (9, 1.0)):
            if pr.poll() is not None:
                break
            try:
                os.killpg(pr.pid, sinal)
            except OSError:
                pass
            try:
                pr.wait(timeout=espera)
            except subprocess.TimeoutExpired:
                pass
        shutil.rmtree(perfil, ignore_errors=True)
    if not ok:
        raise Falhou("o Chrome não gerou o PDF. Abra o RESUMO_*.html e use Arquivo > Imprimir > Salvar como PDF")


def pastas_da_diaria(cfg: dict, destinos: list, diaria: str) -> list:
    if not RE_DIARIA.match(diaria or ""):
        raise Falhou(f"diária inválida: {diaria}")
    out = [raiz_destino(cfg, d) / diaria / PASTA_REL for d in destinos if Path(d).is_dir()]
    out = [x for x in out if x.is_dir()]
    if not out:
        raise Falhou(f"a diária {diaria} não está nos destinos marcados")
    return out


def trocar_equipe_rolo(cfg: dict, pastas_rel: list, diaria: str, rolo: str, equipe: str | None) -> None:
    """Troca a equipe de um cartão já descarregado, em todas as cópias do relatório dele (a mídia não muda). equipe
    None: volta ao automático (a do cartão, senão a da fonte; o som volta a seguir a câmera)."""
    achou = False
    for pz in pastas_rel:
        j = pz / f"{rolo}.json"
        d = ler_json(j, None) if re.fullmatch(r"[A-Za-z0-9_-]+", rolo or "") else None
        if not d or "entrada" not in d:
            continue
        if equipe is None:  # a equipe gravada na descarga fica como estava
            d["entrada"].pop("equipe_mao", None)
            d["entrada"].pop("equipe_manual", None)
        else:
            d["entrada"]["equipe_mao"] = equipe_limpa(equipe)
        gravar_json(j, d)
        gerar_relatorio_diaria(pz, diaria, cfg)
        achou = True
    if not achou:
        raise Falhou(f"o cartão {rolo} não está nos relatórios da {diaria}")


def _csv_renumerado(p: Path, velho: str, novo: str, pasta_fonte: str) -> bytes:
    """LOG_*.csv e *_tecnico.csv com o cartão novo nas colunas do rolo e do caminho. O resto da planilha do logger fica
    como está, byte a byte."""
    dados = p.read_bytes()
    enc = next(x for x in ("utf-8", "cp1252", "mac_roman") if _decodifica(dados, x))
    linhas = dados.decode(enc).splitlines(keepends=True)
    sep = max(",;\t", key=lambda c: linhas[0].count(c)) if linhas else ","
    v = re.escape(velho)
    out = []
    for i, ln in enumerate(linhas):
        if i:
            ln = re.sub(rf"(^|{sep})(\"?){v}(\"?)(?={sep})", rf"\g<1>\g<2>{novo}\g<3>", ln, count=1)
            ln = ln.replace(f"{pasta_fonte}/{velho}/", f"{pasta_fonte}/{novo}/")
        out.append(ln)
    return "".join(out).encode(enc)


def _decodifica(b: bytes, enc: str) -> bool:
    try:
        b.decode(enc)
        return True
    except UnicodeDecodeError:
        return False


def _entrada_trocada(en: dict, rolo: str, diaria: str) -> dict:
    """A entrada do cartão com o número ou a diária nova, e a troca no histórico."""
    e = {**en, "rolo": rolo, "diaria": diaria}
    if rolo != en["rolo"]:
        e["renumerado"] = (en.get("renumerado") or []) + [{"de": en["rolo"], "para": rolo, "quando": agora()}]
    if diaria != en["diaria"]:
        anotar(e, f"mudou da {en['diaria']} para a {diaria}")
    return e


def anotar(en: dict, oque: str) -> None:
    """Acrescenta ao histórico do cartão (00_RELATORIOS/<cartão>.json)."""
    en["historico"] = (en.get("historico") or []) + [{"quando": agora(), "oque": oque}]


def apagar_pastas_vazias(p: Path) -> None:
    """Só pastas, e só as vazias: rmdir se recusa a apagar o que tem arquivo."""
    for x in [*sorted((x for x in p.rglob("*") if x.is_dir()), reverse=True), p]:
        try:
            x.rmdir()
        except OSError:
            pass


def _recolher_diaria_vazia(r: Path, velha: str, nova: str, marca: str) -> None:
    """A diária que ficou sem cartão nenhum sai da lista: o que sobrou (relatórios) vai para a cópia de segurança. Com
    qualquer arquivo fora de 00_RELATORIOS, fica onde está."""
    p = r / velha
    if not p.is_dir() or any(ler_json(j, {}).get("entrada") for j in (p / PASTA_REL).glob("*.json")) or any(
            x.is_file() and not x.name.startswith("._") and x.name != ".DS_Store" and not x.is_relative_to(p / PASTA_REL)
            for x in p.rglob("*")):
        return
    info = p / PASTA_REL / INFO_DIARIA
    if info.is_file() and not (r / nova / PASTA_REL / INFO_DIARIA).exists():
        shutil.copy2(info, r / nova / PASTA_REL / INFO_DIARIA)
    destino = r / PASTA_INDICE / marca / "diaria_vazia" / velha
    destino.parent.mkdir(parents=True, exist_ok=True)
    p.rename(destino)


def mudar_diaria(cfg: dict, raizes: list, rolos: list, para: str, simular: bool = False) -> dict:
    """Leva cartões já descarregados para outra diária (ex.: descarregados depois da meia-noite com a data errada)."""
    m = RE_DIARIA.match(para or "")
    try:
        dt.datetime.strptime(m.group(2), "%y%m%d")
    except (AttributeError, ValueError):
        raise Falhou(f"diária inválida: {para} (ex.: D08_261215)")
    return renumerar(cfg, raizes, {r: r for r in rolos}, simular, para)


# ───────────────────────────── conferir de novo, marcar retirados ─────────────────────────────

class Conferencia:
    """O andamento de uma conferência, para a tela e para o cancelar."""
    def __init__(self):
        self.lock, self.feito, self.total, self.msg, self.cancelar = threading.Lock(), 0, 0, "lendo os relatórios", False

    def andou_conf(self, n: int) -> None:
        with self.lock:
            self.feito += n


def _mexido_em(d: dict) -> str:
    return max([d["entrada"].get("fim", ""), *(h["quando"] for h in d["entrada"].get("historico") or [])])


def _gravar_no_indice(r: Path, en: dict) -> None:
    ix = r / PASTA_INDICE / "descargas.json"
    if ix.is_file():
        idx = indice_do_hd(r)
        idx["rolos"][en["rolo"]] = en
        gravar_json(ix, idx)


def conferir_de_novo(cfg: dict, raizes: list, diarias: list, rolo: str = "", job: Conferencia | None = None) -> list:
    """Relê a mídia dos HDs e compara com o hash lido do cartão na descarga. Um cartão "com erro" volta a PODE FORMATAR se as
    cópias que o projeto pede baterem agora, todas, com hash do cartão. Só lê a mídia; atualiza relatórios e índice."""
    job = job or Conferencia()
    raizes = [r for r in raizes if (r / PASTA_INDICE / "descargas.json").is_file()]
    cartoes = {}
    for _, dia, _, d in relatorios_dos_rolos(raizes):
        en = d["entrada"]
        if dia in diarias and d.get("clipes") and (not rolo or en["rolo"] == rolo):
            velho = cartoes.get((dia, en["rolo"]))
            if not velho or _mexido_em(d) > _mexido_em(velho):  # um HD pode ter ficado fora da última conferência
                cartoes[dia, en["rolo"]] = d
    if not cartoes:
        raise Falhou("não achei " + (f"o {rolo}" if rolo else "cartão nenhum") + " nos HDs marcados")
    for d in cartoes.values():
        novo_hash(d["entrada"]["alg"])  # sem a biblioteca do XXH64, para aqui
        fonte_por_id(cfg, d["entrada"]["fonte"])
        job.total += len(raizes) * sum(c["bytes"] for c in d["clipes"] if not c.get("retirado"))
    saida = []
    for (dia, nome), d in sorted(cartoes.items()):
        en, clipes = d["entrada"], d["clipes"]
        vivos = [c for c in clipes if not c.get("retirado")]
        job.msg = f"{nome} · {dia}"

        def um_hd(r: Path) -> dict:
            pasta, out = pasta_do_rolo(r / dia, d, cfg), {}
            for c in vivos:
                if job.cancelar:
                    raise Cancelado()
                arq = pasta / c["arquivo"] if pasta else None
                if not arq or not arq.is_file():
                    out[c["arquivo"]] = "faltando"
                    job.andou_conf(c["bytes"])
                    continue
                try:
                    h = hash_arquivo(arq, en["alg"], job)
                except OSError as e:
                    out[c["arquivo"]] = f"erro ao ler: {e}"
                    continue
                out[c["arquivo"]] = "ok" if h == c["hash"] else f"DIFERENTE ({h})"
            return out

        with ThreadPoolExecutor(max_workers=len(raizes)) as ex:
            achado = dict(zip(raizes, ex.map(um_hd, raizes)))
        sem_cartao = [c for c in vivos if c.get("origem") not in (None, "ok") or c["hash"] == "ERRO-LEITURA-CARTAO"]
        bons = [r for r in raizes if vivos and all(v == "ok" for v in achado[r].values())]
        problemas = [{"arquivo": a, "hd": nome_hd(str(r)), "erro": v} for r in raizes for a, v in achado[r].items() if v != "ok"]
        for c in vivos:
            c["destinos"] = {**c["destinos"], **{str(r): achado[r][c["arquivo"]] for r in raizes}}
            c["ok"] = all(achado[r][c["arquivo"]] == "ok" for r in raizes) and c not in sem_cartao
        en["destinos"] = {**en["destinos"], **{str(r): r in bons for r in raizes}}
        pede, antes = cfg["copias_minimas"], en["pode_formatar"]
        tirados = len(clipes) - len(vivos)
        boas = n_discos(bons)
        if boas >= pede and not sem_cartao and (antes or not tirados):
            en.update(pode_formatar=True, status="ok", copias_boas=boas)
        elif problemas or sem_cartao:
            en.update(pode_formatar=False, status="com erro", copias_boas=boas)
        # sem problema, mas com menos HDs do que o projeto pede: a situação de antes continua valendo
        en["arquivos_com_erro"] = sum(1 for c in vivos if not c["ok"])
        if en["pode_formatar"]:
            msg = "tudo confere" + ("" if antes else ": agora PODE FORMATAR")
        elif sem_cartao:
            msg = f"{pl(len(sem_cartao), 'arquivo não tem', 'arquivos não têm')} hash confiável do cartão: monte o cartão e use Retomar/conferir"
        elif problemas:
            msg = f"{pl(len(problemas), 'problema', 'problemas')}: NÃO FORMATE"
        elif boas < pede:
            msg = f"confere em {pl(boas, 'HD', 'HDs')}, e o projeto pede {pede}: plugue e marque os outros para liberar"
        else:
            msg = f"o que está nos HDs confere, mas {pl(tirados, 'arquivo foi retirado', 'arquivos foram retirados')}: não libero para formatar"
        anotar(en, "conferido de novo em " + " e ".join(nome_hd(str(r)) for r in raizes) + f": {msg}")
        for r in raizes:
            escrever_relatorios(r, {"diaria": dia, "rolo": nome, "fonte": fonte_por_id(cfg, en["fonte"])}, en, clipes, cfg)
            _gravar_no_indice(r, en)
        saida.append({"rolo": nome, "diaria": dia, "ok": not problemas and not sem_cartao, "pode": en["pode_formatar"], "msg": msg,
                      "problemas": problemas[:50]})
    return saida


def arquivos_do_cartao(cfg: dict, raizes: list, diaria: str, rolo: str) -> list:
    """Os arquivos da descarga de um cartão, com os HDs onde cada um falta."""
    achados = [(r, d) for r, dia, _, d in relatorios_dos_rolos(raizes) if dia == diaria and d["entrada"]["rolo"] == rolo]
    if not achados:
        raise Falhou(f"o cartão {rolo} não está nos relatórios da {diaria}")
    pastas = {r: pasta_do_rolo(r / diaria, d, cfg) for r, d in achados}
    return [{"arquivo": c["arquivo"], "bytes": c["bytes"], "repetido": c.get("repetido", ""),
             "retirado": (c.get("retirado") or {}).get("motivo", ""),
             "falta": [nome_hd(str(r)) for r, p in pastas.items() if not p or not (p / c["arquivo"]).is_file()]}
            for c in achados[0][1]["clipes"]]


def marcar_retirados(cfg: dict, raizes: list, diaria: str, rolo: str, arquivos: list, motivo: str) -> int:
    """Diz quais arquivos do cartão saíram de propósito (a lista toda: quem não está nela volta). Nada é apagado: eles só
    deixam de contar nos relatórios, no log e na timeline."""
    todos = {a["arquivo"]: a for a in arquivos_do_cartao(cfg, raizes, diaria, rolo)}
    motivo = " ".join(motivo.split())[:120]
    if set(arquivos) - set(todos):
        raise Falhou("a lista tem arquivo que não é deste cartão")
    if not motivo and any(not todos[a]["retirado"] for a in arquivos):
        raise Falhou("escreva o motivo")
    hashes, dias = set(), {diaria}
    for r, dia, j, d in relatorios_dos_rolos(raizes):
        if dia != diaria or d["entrada"]["rolo"] != rolo:
            continue
        for c in d["clipes"]:
            if c["arquivo"] not in arquivos:
                c.pop("retirado", None)
                continue
            hashes.add(c["hash"])
            if not c.get("retirado") or motivo:
                c["retirado"] = {"motivo": motivo, "quando": agora()} if not c.get("retirado") else c["retirado"]
        anotar(d["entrada"], f"{pl(len(arquivos), 'arquivo retirado', 'arquivos retirados')}" + (f": {motivo}" if motivo else ""))
        gravar_json(j, d)
        _gravar_no_indice(r, d["entrada"])
    for _, dia, j, d in relatorios_dos_rolos(raizes):  # o repetido de um clipe que saiu passa a ser o que conta
        soltos = [c for c in d.get("clipes") or [] if c.get("repetido") == rolo and c["hash"] in hashes]
        if soltos:
            for c in soltos:
                del c["repetido"]
            gravar_json(j, d)
            dias.add(dia)
    for dia in dias:
        pastas = [r / dia / PASTA_REL for r in raizes if (r / dia / PASTA_REL).is_dir()]
        for pz in pastas:
            gerar_relatorio_diaria(pz, dia, cfg)
        resumo_diaria(cfg, pastas, dia)
    return len(arquivos)


def renumerar(cfg: dict, raizes: list, mapa: dict, simular: bool = False, para_dia: str = "") -> dict:
    """Troca o número de cartões já descarregados ({"A010": "A009", "A011": "A010"}), em todos os HDs juntos: pasta da
    mídia (só o nome; nenhum arquivo é aberto nem copiado), índice, relatórios, arquivo de hash, planilha de log,
    miniaturas e JPGs de burn-in. A pasta é achada pelos clipes: serve também para acertar o que foi renomeado no Finder.
    O ASC MHL fica como foi escrito (os caminhos dele são relativos à pasta). Antes, copia índice e relatórios para
    _DESCARGAS/renumerado_<hora>/; se algo falhar no meio, desfaz tudo nos dois HDs.
    para_dia: leva os cartões do mapa para essa diária (o número pode ficar o mesmo). Os JPGs de burn-in, que têm a data
    gravada na imagem, e a diária que ficar vazia vão para a mesma cópia de segurança."""
    mapa = {str(v).strip().upper(): str(n).strip().upper() for v, n in mapa.items()}
    raizes = [r for r in raizes if (r / PASTA_INDICE / "descargas.json").is_file()]
    if not raizes or not mapa:
        raise Falhou("nenhum HD com o projeto, ou nenhum cartão para renumerar")
    indice = ler_indice(raizes)
    fontes = {f["id"]: f for f in cfg.get("fontes", [])}
    if len(set(mapa.values())) != len(mapa):
        raise Falhou("dois cartões não podem ficar com o mesmo número")
    for v, n in mapa.items():
        e = indice.get(v)
        if not e or e.get("status") == "cancelado" or e.get("fonte") not in fontes:
            raise Falhou(f"o cartão {v} não está no índice dos HDs")
        f = fontes[e["fonte"]]
        if not re.fullmatch(rf"{re.escape(f['rolo'])}\d{{3,4}}", n) or (v == n and not para_dia):
            raise Falhou(f"número inválido para o {v}: use {f['rolo']} e 3 números, diferente do atual")
        if para_dia == e["diaria"]:
            raise Falhou(f"o {v} já está na {para_dia}")
        if n not in mapa and n in indice and indice[n].get("status") != "cancelado":  # pasta alheia: conferida adiante
            raise Falhou(f"{n} já é outro cartão ({indice[n].get('diaria')}). Renumere aquele antes")
        pede = sum(bool(x) for x in (e.get("destinos") or {}).values())
        if len(raizes) < pede:
            raise Falhou(f"o {v} está em {pede} HDs e só {len(raizes)} está marcado: plugue e marque todos, para os "
                         "números ficarem iguais")
    mover, textos, guardar, dias, plano = [], [], [], set(), []
    for r in raizes:
        origens, alvos = set(), {}
        for v, n in mapa.items():
            e, f = indice[v], fontes[indice[v]["fonte"]]
            dia, rel = r / e["diaria"], r / e["diaria"] / PASTA_REL
            dia2 = r / (para_dia or e["diaria"])
            rel2 = dia2 / PASTA_REL
            d = ler_json(rel / f"{v}.json", None)
            if not d or "entrada" not in d:
                raise Falhou(f"não achei o relatório do {v} em {rel}")
            atual = pasta_do_rolo(dia, d, cfg)
            if atual is None:
                raise Falhou(f"não achei a pasta do {v} em {dia}")
            if atual in origens:
                raise Falhou(f"dois cartões apontam para a pasta {atual}: confira à mão")
            origens.add(atual)
            alvos[v] = (atual, dia2 / f["pasta"] / n)
            dias |= {e["diaria"], dia2.name}
            plano.append({"hd": nome_hd(str(r)), "diaria": e["diaria"], "de": v, "para": n, "pasta_de": atual.name,
                          "pasta_para": n, "diaria_para": dia2.name})
            # relatórios
            d["entrada"] = _entrada_trocada(d["entrada"], n, dia2.name)
            for c in d.get("clipes") or []:
                if (c.get("frame") or "").startswith(f"frames/{v}/"):
                    c["frame"] = f"frames/{n}/" + c["frame"].split("/", 2)[2]
            textos.append((rel / f"{v}.json", rel2 / f"{n}.json",
                           json.dumps(d, ensure_ascii=False, indent=1).encode("utf-8")))
            for alg in HASHES:
                h = rel / f"{v}.{alg}"
                if h.is_file():
                    textos.append((h, rel2 / f"{n}.{alg}", "".join(
                        re.sub(rf"^(\S+  ){re.escape(f['pasta'])}/{re.escape(v)}/", rf"\g<1>{f['pasta']}/{n}/", ln)
                        for ln in h.read_text(encoding="utf-8").splitlines(keepends=True)).encode("utf-8")))
            for a, b in ((f"{v}_tecnico.csv", f"{n}_tecnico.csv"), (f"LOG_{v}.csv", f"LOG_{n}.csv")):
                if (rel / a).is_file():
                    textos.append((rel / a, rel2 / b, _csv_renumerado(rel / a, v, n, f["pasta"])))
            if (rel / "frames" / v).is_dir():
                mover.append((rel / "frames" / v, rel2 / "frames" / n))
            for jpg in sorted((rel / f"FRAMES_{e['diaria']}").rglob(f"{v}_*.jpg")):
                if para_dia:
                    guardar.append(jpg)
                else:
                    mover.append((jpg, jpg.with_name(n + jpg.name[len(v):])))
        for atual, alvo in alvos.values():
            if atual != alvo:
                if alvo.exists() and alvo not in origens:
                    raise Falhou(f"a pasta {alvo} já existe e é de outro cartão")
                mover.append((atual, alvo))
    mover = [(a, b) for a, b in mover if a != b]
    saem = {a for a, _ in mover} | {a for a, _, _ in textos}
    guardar = sorted(set(guardar) | {b for _, b in mover if b.exists() and b not in saem}
                     | {b for _, b, _ in textos if b.exists() and b not in saem})  # sobras de descarga cancelada
    if any(x.is_dir() and x.parent.name != "frames" for x in guardar):
        raise Falhou("sobrou uma pasta de mídia no caminho: confira à mão")
    R = {"plano": plano, "diarias": sorted(dias), "simulado": simular}
    if simular:
        return R
    marca = base = f"renumerado_{dt.datetime.now():%Y%m%d_%H%M%S}"
    k = 2
    while any((r / PASTA_INDICE / marca).exists() for r in raizes):  # duas trocas no mesmo segundo
        marca, k = f"{base}_{k}", k + 1
    copias, feitos, escritos = [], [], []
    indices = {r: indice_do_hd(r) for r in raizes}  # antes de mexer: se estiver danificado, sai dos relatórios
    novas = [r / para_dia for r in raizes if para_dia and not (r / para_dia).exists()]

    def mv(a: Path, b: Path) -> None:
        if b.exists():
            raise OSError(f"{b} já existe")
        b.parent.mkdir(parents=True, exist_ok=True)
        a.rename(b)
        feitos.append((a, b))

    def raiz_de(x: Path) -> Path:
        return next(r for r in raizes if x.is_relative_to(r))

    try:
        for r in raizes:
            (r / PASTA_INDICE / marca).mkdir()
            for x in [r / PASTA_INDICE / "descargas.json"] + [a for a, _, _ in textos if a.is_relative_to(r)]:
                c = r / PASTA_INDICE / marca / x.relative_to(r)
                c.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(x, c)
                if c.read_bytes() != x.read_bytes():
                    raise OSError(f"a cópia de segurança de {x.name} não confere")
                copias.append((c, x))
        for x in guardar:
            r = raiz_de(x)
            mv(x, r / PASTA_INDICE / marca / "sobras" / x.relative_to(r))
        meio = [(a, a.with_name(f".renumerar_{i}_{a.name}"), b) for i, (a, b) in enumerate(mover)]
        for a, m, _ in meio:  # dois tempos: A011 → A010 enquanto A010 → A009
            mv(a, m)
        for _, m, b in meio:
            mv(m, b)
        for a, _, _ in textos:
            a.unlink()
        for _, b, dados in textos:
            escritos.append(b)
            b.parent.mkdir(parents=True, exist_ok=True)
            b.write_bytes(dados)
        for r in raizes:
            ix = r / PASTA_INDICE / "descargas.json"
            idx = indices[r]
            novo = {}
            for k, e in idx["rolos"].items():
                if k in mapa:
                    n = mapa[k]
                    novo[n] = _entrada_trocada(e, n, para_dia or e["diaria"])
                elif k not in mapa.values():  # cancelada que ocupava o número novo: sai (fica na cópia)
                    novo[k] = e
            gravar_json(ix, {**idx, "rolos": novo})
    except Exception as e:  # noqa: BLE001
        falhas = []
        for a, b in reversed(feitos):
            try:
                b.rename(a)
            except OSError as x:
                falhas.append(str(x))
        for b in escritos:
            b.unlink(missing_ok=True)
        for c, x in copias:
            try:
                shutil.copy2(c, x)
            except OSError as y:
                falhas.append(str(y))
        for x in novas:
            apagar_pastas_vazias(x)
        raise Falhou(f"não consegui renumerar: {e}. " + (
            f"ATENÇÃO, não deu para desfazer tudo: {'; '.join(falhas)}. A cópia está em {PASTA_INDICE}/{marca}"
            if falhas else "Desfiz tudo: os HDs estão como antes"))
    guardar_numeracao(cfg, raizes, {v: indice[v].get("impressao", "") for v in mapa})
    R["avisos"] = []
    for _, _, j, d in relatorios_dos_rolos(raizes):  # quem era repetido de um cartão que trocou de número
        if any(mapa.get(c.get("repetido"), c.get("repetido")) != c.get("repetido") for c in d.get("clipes") or []):
            for c in d["clipes"]:
                if c.get("repetido") in mapa:
                    c["repetido"] = mapa[c["repetido"]]
            gravar_json(j, d)
            dias.add(j.parent.parent.name)
    for r in raizes if para_dia else []:
        for velha in {indice[v]["diaria"] for v in mapa}:
            try:
                _recolher_diaria_vazia(r, velha, para_dia, marca)
            except OSError as e:
                R["avisos"].append(f"não consegui recolher a {velha} vazia no {nome_hd(str(r))}: {e}")
    for dia in sorted(dias):
        pastas = [r / dia / PASTA_REL for r in raizes if (r / dia / PASTA_REL).is_dir()]
        if not pastas:
            continue
        for pz in pastas:
            gerar_relatorio_diaria(pz, dia, cfg)
        resumo_diaria(cfg, pastas, dia)
    R["copia"] = f"{PASTA_INDICE}/{marca}"
    return R


def resumo_diaria(cfg: dict, pastas_rel: list, diaria: str, pdf: bool = False) -> dict:
    """Escreve RESUMO_<diária>.html (e o .pdf, se pedido) em todas as cópias de 00_RELATORIOS da diária."""
    info = ler_info_diaria(pastas_rel)
    base, rolos = copia_completa(pastas_rel)
    R = resumo_dados(rolos, diaria, cfg, info)
    feitos = publicar(base, pastas_rel, f"RESUMO_{diaria}", resumo_html(R), pdf)
    return {"info": info, "texto": resumo_texto(R), "pdf": feitos, "html": str(base / f"RESUMO_{diaria}.html"),
            "equipes": [eq for eq, _ in por_equipe(rolos, cfg)],
            "cartoes": [{"rolo": d["entrada"]["rolo"], "fonte": d["entrada"]["fonte_nome"], "tipo": _tipo_rolo(d, cfg),
                         "equipe": equipe_rolo(d["entrada"], cfg), "origem": origem_equipe(d["entrada"]),
                         "votos": dict(Counter(e for x in (d["entrada"].get("equipe_som_clipes") or {}).values()
                                               for e in x)) if origem_equipe(d["entrada"]) != "manual" else {}}
                        for d in rolos]}


# ───────────────────────────── folha de frames (contact sheet) ─────────────────────────────

def xml_sony(midia: Path) -> dict:
    """O que a câmera Sony grava no XML ao lado do clipe (A001C001_…M01.XML): hora, câmera, lente, curva, fps."""
    x = midia.with_name(midia.stem + "M01.XML")
    if not x.is_file():
        return {}
    try:
        raiz = ET.parse(x).getroot()
    except (ET.ParseError, OSError):
        return {}
    out = {}
    for el in raiz.iter():
        tag = el.tag.split("}")[-1]
        if tag == "CreationDate":
            out["criado"] = el.get("value", "")
        elif tag == "Device":
            out["camera"], out["serie"] = el.get("modelName", ""), el.get("serialNo", "")
        elif tag == "Lens":
            out["lente"] = el.get("modelName", "")
        elif tag == "VideoFrame":
            out["fps_captura"], out["fps_formato"] = el.get("captureFps", ""), el.get("formatFps", "")
        elif tag == "Item" and el.get("name") == "CaptureGammaEquation":
            out["gamma"] = el.get("value", "")
    return out


def _fps_num(s: str) -> float:
    try:
        return float(re.sub(r"[^0-9.]", "", s or "") or 0)
    except ValueError:
        return 0.0


def _mmss(s: float) -> str:
    s = int(round(s or 0))
    return f"{s // 3600}:{s % 3600 // 60:02d}:{s % 60:02d}" if s >= 3600 else f"{s // 60}:{s % 60:02d}"


GAMMAS = {"s-log3-cine": "S-Log3", "s-log3": "S-Log3", "s-log2": "S-Log2", "rec709": "Rec.709", "hlg": "HLG",
          "s-cinetone": "S-Cinetone"}


def folha_dados(pasta: Path, diaria: str, cfg: dict) -> dict:
    """Os clipes de vídeo da diária, rolo a rolo, com frame e o que identifica cada um (a partir de uma cópia de
    00_RELATORIOS e da mídia ao lado dela)."""
    info = ler_info_diaria([pasta])
    raiz_dia = pasta.parent
    rolos, sem_imagem = [], []
    grupos = por_equipe(rolos_da_pasta(pasta), cfg)
    varias = len(grupos) > 1
    for d in [d for _, rs in grupos for d in rs]:  # equipe por equipe, cada uma na ordem dos rolos
        en = d["entrada"]
        eq = equipe_rolo(en, cfg)
        video = [c for c in d["clipes"] if (c.get("meta") or {}).get("tipo") == "video"
                 or Path(c["arquivo"]).suffix.lower() in EXT_VIDEO]
        midia_fora = [c for c in d.get("fora", []) if c.get("meta")]
        if midia_fora:
            sem_imagem.append((f"{rot_equipe(eq)}: " if varias else "") + f"{en['rolo']} · {en['fonte_nome']} · fora da conta: "
                              + fora_txt(midia_fora))
        if not video and not d["clipes"]:
            continue
        if not video:
            n = len([c for c in d["clipes"] if (c.get("meta") or {}).get("tipo") == "audio"]) or len(d["clipes"])
            sem_imagem.append((f"{rot_equipe(eq)}: " if varias else "")
                              + f"{en['rolo']} · {en['fonte_nome']} · {pl(n, 'clipe', 'clipes')}"
                              + (f" · {duracao_txt(en['duracao'])}" if en.get("duracao") else ""))
            continue
        fonte = next((f for f in cfg.get("fontes", []) if f["id"] == en["fonte"]), {})
        pasta_rolo = pasta_do_rolo(raiz_dia, d, cfg) or raiz_dia / fonte.get("pasta", "") / en["rolo"]
        if fonte and pasta_rolo.is_dir():  # clipe tirado do HD depois da descarga (repetido de outra diária): sai, e avisa
            aqui = [c for c in video if (pasta_rolo / c["arquivo"]).is_file()]
            if len(aqui) < len(video):
                sem_imagem.append((f"{rot_equipe(eq)}: " if varias else "") + f"{en['rolo']} · {en['fonte_nome']} · "
                                  + f"{pl(len(video) - len(aqui), 'clipe', 'clipes')} fora do HD")
                video = aqui
            if not video:
                continue
        log = ler_log(pasta / f"LOG_{en['rolo']}.csv")
        cams, lentes, gammas, formatos, clipes = Counter(), Counter(), Counter(), Counter(), []
        for c in sorted(video, key=lambda c: c["arquivo"]):
            m = c.get("meta") or {}
            x = xml_sony(pasta_rolo / c["arquivo"]) if fonte else {}
            if x.get("camera"):
                cams[(x["camera"] + (f" nº {x['serie']}" if x.get("serie") else ""))] += 1
            if x.get("lente"):
                lentes[x["lente"]] += 1
            if x.get("gamma"):
                gammas[GAMMAS.get(x["gamma"].lower(), x["gamma"])] += 1
            f = _formato(m)
            if f:
                formatos[f] += 1
            cap, fmt = _fps_num(x.get("fps_captura", "")), _fps_num(x.get("fps_formato", ""))
            lento = f"câmera lenta {x['fps_captura']} → {x['fps_formato']}" if cap and fmt and abs(cap - fmt) > 0.1 \
                else ""
            linha = log.get(Path(c["arquivo"]).name.lower(), {})
            bom = linha.get("Good Take", "").lower() not in ("", "0", "false", "não", "nao", "n")
            clipes.append({"nome": Path(c["arquivo"]).stem, "frame": c.get("frame"), "tc": m.get("tc_in", ""),
                           "midia": str(pasta_rolo / c["arquivo"]) if fonte else "",
                           "fps": m.get("fps"), "w": m.get("largura"), "h": m.get("altura"),
                           "dur": m.get("duracao", 0), "hora": (x.get("criado") or "")[11:16],
                           "lente": x.get("lente", ""), "alertas": c.get("alertas", []), "lento": lento,
                           "cena": " · ".join(f"{rot} {linha[k]}" for rot, k in (("Cena", "Scene"), ("Plano", "Shot"),
                                                                                  ("Take", "Take")) if linha.get(k)),
                           "bom": bom, "desc": linha.get("Description", ""), "ok": c.get("ok", True)})
        rolos.append({"rolo": en["rolo"], "fonte": en["fonte_nome"], "fonte_cfg": fonte, "clipes": clipes, "equipe": eq,
                      "duracao": sum(c["dur"] for c in clipes), "cameras": [k for k, _ in cams.most_common()],
                      "lentes": [k for k, _ in lentes.most_common()], "gamma": [k for k, _ in gammas.most_common()],
                      "formatos": [k for k, _ in formatos.most_common()]})
    return {"projeto": cfg["projeto"], "producao": cfg.get("producao", ""), "diaria": diaria,
            "data": data_txt(diaria), "info": info, "rolos": rolos, "sem_imagem": sem_imagem, "varias": varias}


def folha_html(F: dict) -> str:
    e = html.escape
    info = F["info"]
    n_dia = F["diaria"].split("_")[0]
    extra = " · ".join(f"{rot}: {e(info[k])}" for rot, k in (("Locação", "locacao"), ("Equipe", "equipe"))
                       if info.get(k))
    n_clipes = sum(len(r["clipes"]) for r in F["rolos"])
    secoes, vistas = [], set()
    for r in F["rolos"]:
        cab = [f"{pl(len(r['clipes']), 'clipe', 'clipes')}", duracao_txt(r["duracao"])]
        cab += r["cameras"][:2] + [" / ".join(r["formatos"][:3])] + r["gamma"][:1]
        cards = []
        for c in r["clipes"]:
            img = (f"<img src='{e(c['frame'])}'>" if c["frame"] else "<div class=semf>sem frame</div>")
            pre, _, suf = c["nome"].partition("_")
            l2 = " · ".join(x for x in (f"TC {c['tc']}" if c["tc"] else "", f"gravado {c['hora']}" if c["hora"] else "")
                            if x)
            l3 = c["lente"] if len(r["lentes"]) > 1 else ""
            marca = []
            if c["cena"] or c["bom"]:
                marca.append(f"<div class=log>{e(c['cena'])}{' ★' if c['bom'] else ''}</div>")
            if c["desc"]:
                marca.append(f"<div class=desc>{e(c['desc'])}</div>")
            avis = [c["lento"]] if c["lento"] else []
            avis += c["alertas"]
            if not c["ok"]:
                avis.insert(0, "NÃO CONFERIDO")
            cards.append(f"<div class=card>{img}<div class=t><div class=l1><b>{e(pre)}</b>"
                         f"<span class=suf>{'_' + e(suf) if suf else ''}</span><span class=dur>{_mmss(c['dur'])}</span>"
                         f"</div><div class=l2>{e(l2)}</div>{f'<div class=l2>{e(l3)}</div>' if l3 else ''}"
                         f"{''.join(marca)}{''.join(f'<div class=av>{e(a)}</div>' for a in avis)}</div></div>")
        lentes = (f"<div class=sub>Lente: {e(r['lentes'][0])}</div>" if len(r["lentes"]) == 1 else "")
        eqh = ""
        if F.get("varias"):  # cada equipe abre com o nome, a locação e a nota dela
            pre_eq = f"{e(rot_equipe(r['equipe']))} · "
            if r["equipe"] not in vistas:
                vistas.add(r["equipe"])
                qi = info_equipe(info, r["equipe"])
                eqh = (f"<div class=eqb><b>{e(rot_equipe(r['equipe']))}</b>"
                       f"{' · ' + e(qi['locacao']) if qi.get('locacao') else ''}"
                       f"{'<br>' + e(qi['nota']) if qi.get('nota') else ''}</div>")
        else:
            pre_eq = ""
        secoes.append(f"<section>{eqh}<h2>{pre_eq}{e(r['fonte'])} <span>· rolo {e(r['rolo'])}</span></h2>"
                      f"<div class=sub>{e(' · '.join(x for x in cab if x))}</div>{lentes}"
                      f"<div class=grade>{''.join(cards)}</div></section>")
    log_aviso = ""
    if not any(c["cena"] or c["desc"] for r in F["rolos"] for c in r["clipes"]):
        log_aviso = " Cena, take e descrição aparecem quando a planilha do log (LOG_*.csv) é preenchida."
    som = (f"<p class='sub som'>Sem imagem (som e outros): {e('; '.join(F['sem_imagem']))}</p>" if F["sem_imagem"] else "")
    return f"""<!doctype html><html lang=pt-BR><meta charset=utf-8><title>Frames {e(F['diaria'])}</title>
<style>
@page{{size:A4;margin:9mm 9mm 10mm}}*{{box-sizing:border-box}}
body{{font:9.5px/1.3 -apple-system,Helvetica,Arial,sans-serif;color:#111;margin:0}}
header{{display:flex;justify-content:space-between;align-items:flex-end;border-bottom:2px solid #111;padding-bottom:5px;margin-bottom:6px}}
h1{{font-size:18px;margin:0}}.dia{{text-align:right;font-size:12px}}.dia b{{font-size:20px;display:block}}
.nota{{color:#555;margin:0 0 8px}}section+section{{break-before:page}}h2{{font-size:12.5px;margin:10px 0 1px}}
.sub.som{{margin-top:10px}}h2 span{{font-weight:400;color:#555}}
.sub{{color:#444;margin:0 0 4px}}.grade{{display:grid;grid-template-columns:repeat(3,1fr);gap:7px 7px}}
.card{{break-inside:avoid;border:1px solid #ddd;border-radius:4px;overflow:hidden}}
.card img,.semf{{display:block;width:100%;aspect-ratio:2/1;object-fit:cover;background:#222}}.semf{{color:#aaa;text-align:center;padding-top:14%}}
.t{{padding:3px 5px 4px}}.l1{{display:flex;align-items:baseline;gap:2px;font-size:11px}}.suf{{color:#777;font-size:9px}}
.dur{{margin-left:auto;font-variant-numeric:tabular-nums}}.l2{{color:#444;font-variant-numeric:tabular-nums}}
.log{{font-weight:600;margin-top:1px}}.desc{{color:#222;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden}}
.av{{color:#8a5a00;background:#fff3d6;border-radius:3px;padding:0 3px;margin-top:2px;display:inline-block}}
footer{{color:#777;margin-top:10px;border-top:1px solid #ddd;padding-top:4px}}
.eqb{{font-size:12px;border-left:3px solid #111;padding:2px 8px;margin:4px 0 6px}}.eqb b{{font-size:15px}}
</style>
<header><div><h1>{e(F['projeto'])}</h1><div>{e(F['producao'])}{' · ' + extra if extra else ''}</div></div>
<div class=dia><b>{e(n_dia)}</b>{e(F['data'])}</div></header>
<p class=nota>Folha de frames · {pl(n_clipes, 'clipe', 'clipes')} de vídeo. Cada clipe pelo nome do arquivo (rolo + nº do
clipe, ex.: A001C001), TC de entrada, hora em que foi gravado e duração. O frame é o do meio do clipe, recortado na janela
do projeto e convertido para Rec.709 de forma aproximada: serve para reconhecer o plano, não para avaliar cor.{log_aviso}</p>
{''.join(secoes)}{som}
<footer>{e(F['diaria'])} · gerado em {dt.datetime.now():%d/%m/%Y %H:%M} pelo Descarga {VERSAO} · relatório completo em
00_RELATORIOS/RELATORIO_{e(F['diaria'])}.html nos HDs</footer></html>"""


def folha_diaria(cfg: dict, pastas_rel: list, diaria: str, pdf: bool = True, raw: bool = False,
                 progresso=None) -> dict:
    """Escreve FRAMES_<diária>.html (e o .pdf) em todas as cópias de 00_RELATORIOS da diária. raw: tira antes, pelo
    Resolve, os frames de RAW que faltam."""
    prog = progresso or (lambda *_: None)
    avisos = frames_raw(cfg, pastas_rel, diaria, prog) if raw else []
    prog("Montando a folha")
    base, _ = copia_completa(pastas_rel)
    F = folha_dados(base, diaria, cfg)
    if not F["rolos"]:
        raise Falhou(f"a diária {diaria} não tem clipes de vídeo")
    if pdf:
        prog("Gerando o PDF")
    feitos = publicar(base, pastas_rel, f"FRAMES_{diaria}", folha_html(F), pdf)
    return {"pdf": feitos, "html": str(base / f"FRAMES_{diaria}.html"), "avisos": avisos,
            "clipes": sum(len(r["clipes"]) for r in F["rolos"])}


# ───────────────────────────── frames com burn-in (JPG para a equipe) ─────────────────────────────
# O ffmpeg do Homebrew vem sem drawtext; o texto é desenhado pelo AppKit via osascript (JavaScript for Automation),
# que todo Mac tem. Um osascript só para a diária inteira.

_BURNIN_JS = r"""ObjC.import('AppKit');
function run(argv){
  const job = JSON.parse($.NSString.stringWithContentsOfFileEncodingError(argv[0], $.NSUTF8StringEncoding, null).js);
  let n = 0;
  for (const it of job.itens){
    const img = $.NSImage.alloc.initWithContentsOfFile(it.entrada);
    if (img.isNil()) continue;
    const src = $.NSBitmapImageRep.imageRepWithData(img.TIFFRepresentation);
    const W = src.pixelsWide, H = src.pixelsHigh;
    const rep = $.NSBitmapImageRep.alloc.initWithBitmapDataPlanesPixelsWidePixelsHighBitsPerSampleSamplesPerPixelHasAlphaIsPlanarColorSpaceNameBytesPerRowBitsPerPixel(null, W, H, 8, 4, true, false, $.NSDeviceRGBColorSpace, 0, 0);
    $.NSGraphicsContext.saveGraphicsState;
    $.NSGraphicsContext.setCurrentContext($.NSGraphicsContext.graphicsContextWithBitmapImageRep(rep));
    src.drawInRect($.NSMakeRect(0, 0, W, H));
    const fs = H * job.escala, m = Math.round(H * 0.035);
    const sombra = $.NSShadow.alloc.init;
    sombra.shadowColor = $.NSColor.colorWithWhiteAlpha(0, 0.55);
    sombra.shadowBlurRadius = fs * 0.25; sombra.shadowOffset = $.NSMakeSize(0, -fs * 0.06);
    function txt(s, tam, mono, peso){
      const f = mono ? $.NSFont.monospacedDigitSystemFontOfSizeWeight(tam, peso) : $.NSFont.systemFontOfSizeWeight(tam, peso);
      const d = $.NSMutableDictionary.alloc.init;
      d.setObjectForKey(f, $.NSFontAttributeName);
      d.setObjectForKey($.NSColor.colorWithWhiteAlpha(1, job.opacidade), $.NSForegroundColorAttributeName);
      d.setObjectForKey(sombra, $.NSShadowAttributeName);
      return {s: $(s), d: d};
    }
    function pos(a, canto){
      if (!a.s.length) return;
      const sz = a.s.sizeWithAttributes(a.d);
      const x = canto[1] === 'e' ? m : W - m - sz.width, y = canto[0] === 'b' ? m : H - m - sz.height;
      a.s.drawAtPointWithAttributes($.NSMakePoint(x, y), a.d);
    }
    pos(txt(it.se, fs * 0.85, false, 0.23), 'ce'); pos(txt(it.sd, fs * 0.85, true, 0.23), 'cd');
    pos(txt(it.ie, fs * 1.15, false, 0.4), 'be'); pos(txt(it.id, fs * 1.15, true, 0.4), 'bd');
    $.NSGraphicsContext.restoreGraphicsState;
    const props = $.NSDictionary.dictionaryWithObjectForKey($.NSNumber.numberWithDouble(job.qualidade), $.NSImageCompressionFactor);
    const dados = rep.representationUsingTypeProperties($.NSBitmapImageFileTypeJPEG, props);
    if (dados.writeToFileAtomically(it.saida, true)) n++;
  }
  return String(n);
}
"""

BURNIN_LARGURA = 1920
BURNIN_OPACIDADE = 0.72


def _tc_do_frame(tc_in: str, n: int, fps: Fraction | None) -> str:
    """TC do n-ésimo frame do clipe. Drop-frame (;) não é contado: aí fica o TC de entrada."""
    if not tc_in or ";" in tc_in or not fps:
        return tc_in
    base = round(float(fps))
    fi = frames_de_tc(tc_in, base)
    return tc_de_frames(fi + n, base) if fi is not None else tc_in


def frames_burnin(cfg: dict, pastas_rel: list, diaria: str, largura: int = BURNIN_LARGURA,
                  opacidade: float = BURNIN_OPACIDADE, raw: bool = False, progresso=None) -> dict:
    """Um JPEG por clipe de vídeo (frame do meio, na janela e na curva do projeto) com projeto, diária, câmera, hora,
    nome do clipe e o TC do próprio frame gravados na imagem. Vai para 00_RELATORIOS/FRAMES_<diária>/ em todas as
    cópias. O arquivo se chama <rolo>_<clipe>.jpg: a câmera pode repetir o número de reel em cartões diferentes, e só o nome do clipe misturaria os cartões. Lê a mídia na cópia do HD; não escreve nada fora de 00_RELATORIOS. raw: tira antes, pelo Resolve, os
    frames de RAW que faltam."""
    if not MAC:
        raise Falhou("o burn-in usa o desenho de texto do macOS: só no Mac")
    fm = achar_ffmpeg()
    if not fm:
        raise Falhou("ffmpeg não encontrado")
    prog = progresso or (lambda *_: None)
    avisos = frames_raw(cfg, pastas_rel, diaria, prog) if raw else []
    base, _ = copia_completa(pastas_rel)
    F = folha_dados(base, diaria, cfg)
    if not F["rolos"]:
        raise Falhou(f"a diária {diaria} não tem clipes de vídeo")
    mini = cfg.get("miniaturas", {})
    d = data_da_diaria(diaria)
    cab = " · ".join(x for x in (F["projeto"].upper(), diaria.split("_")[0], f"{d:%d/%m/%Y}" if d else "") if x)
    tmp = Path(tempfile.mkdtemp(prefix="descarga-burnin-"))
    nome_pasta = f"FRAMES_{diaria}"
    saida_base = base / nome_pasta
    saida_base.mkdir(exist_ok=True)
    tarefas = []
    for r in F["rolos"]:
        sub = saida_base / sufixo_equipe(r["equipe"])[1:] if F.get("varias") else saida_base  # EQ1/, EQ2/
        sub.mkdir(exist_ok=True)
        curva, falta = curva_da_fonte(r["fonte_cfg"], cfg)
        if falta:
            avisos.append(f"LUT {falta} não encontrada: rolo {r['rolo']} sem curva")
        for c in r["clipes"]:
            if not c["midia"] or not Path(c["midia"]).is_file():
                avisos.append(f"{c['nome']}: mídia não encontrada no HD")
                continue
            fps = fps_num(c["fps"])
            n = int(c["dur"] * float(fps) / 2) if fps and c["dur"] else 0
            t = (n - 0.5) / float(fps) if fps and n > 0 else max(c["dur"] / 2, 0)
            cena = (c["cena"] + (" ★" if c["bom"] else "")).strip()
            still = still_raw(base, r["rolo"], Path(c["midia"]))
            tarefas.append({"midia": Path(c["midia"]), "still": still, "dur": c["dur"], "t": t, "curva": curva, "w": c["w"], "h": c["h"],
                            "cru": tmp / f"{r['rolo']}_{c['nome']}.jpg", "saida": sub / f"{r['rolo']}_{c['nome']}.jpg",
                            "antigo": sub / f"{c['nome']}.jpg",
                            "se": cab, "sd": r["fonte"] + (f" · gravado {c['hora']}" if c["hora"] else ""),
                            "ie": c["nome"] + (f"   {cena}" if cena else ""),
                            "id": f"TC {_tc_do_frame(c['tc'], n, fps)}" if c["tc"] else ""})

    def tirar(tf: dict) -> bool:
        if tf["midia"].suffix.lower() in EXT_RAW:  # o still já é o frame certo, em log
            w, h = _caber(tf["w"], tf["h"])
            return tf["still"].is_file() and miniatura(fm, tf["still"], 0, tf["cru"], largura, tf["curva"],
                                                       mini.get("janela"), w, h, t=0, q=2, curva_de=tf["midia"])
        return miniatura(fm, tf["midia"], tf["dur"], tf["cru"], largura, tf["curva"], mini.get("janela"),
                         tf["w"], tf["h"], t=tf["t"], q=2)

    try:
        ok = []
        prog("Tirando frames", 0, len(tarefas))
        with ThreadPoolExecutor(max_workers=4) as ex:
            for bom in ex.map(tirar, tarefas):
                ok.append(bom)
                prog("Tirando frames", len(ok), len(tarefas))
        prog("Gravando os dados na imagem")
        itens = []
        for tf, bom in zip(tarefas, ok):
            if bom:
                itens.append({"entrada": str(tf["cru"]), "saida": str(tf["saida"]),
                              **{k: tf[k] for k in ("se", "sd", "ie", "id")}})
            else:
                avisos.append(f"{tf['midia'].stem}: " + ("RAW ainda sem frame (sai pelo Resolve)"
                              if tf["midia"].suffix.lower() in EXT_RAW else "o ffmpeg não tirou o frame"))
        js, job = tmp / "burnin.js", tmp / "burnin.json"
        js.write_text(_BURNIN_JS, encoding="utf-8")
        job.write_text(json.dumps({"escala": 0.032, "opacidade": opacidade, "qualidade": 0.88, "itens": itens},
                                  ensure_ascii=False), encoding="utf-8")
        try:
            r = subprocess.run(["osascript", "-l", "JavaScript", str(js), str(job)], capture_output=True, text=True,
                               timeout=60 + 5 * len(itens))
        except (OSError, subprocess.SubprocessError) as e:
            raise Falhou(f"o osascript falhou: {e}")
        if r.returncode != 0:
            raise Falhou("o osascript falhou: " + (r.stderr or r.stdout).strip()[-300:])
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    feitos = [Path(i["saida"]) for i in itens if Path(i["saida"]).is_file()]
    n_copia, t_copia = 0, len(feitos) * (len(pastas_rel) - 1)
    for pz in pastas_rel:
        if pz != base:
            for f in feitos:
                n_copia += 1
                prog("Copiando para os outros HDs", n_copia, t_copia)
                alvo = pz / f.relative_to(base)
                alvo.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(f, alvo)
    for tf in tarefas:  # até a 1.14 o JPG não levava o rolo no nome: sai o antigo, para o clipe não aparecer duas vezes
        if tf["saida"] in feitos:
            for pz in pastas_rel:
                (pz / tf["antigo"].relative_to(base)).unlink(missing_ok=True)
    return {"pastas": [str(pz / nome_pasta) for pz in pastas_rel], "imagens": len(feitos),
            "clipes": len(tarefas) + sum(1 for a in avisos if "mídia não encontrada" in a), "avisos": avisos}


# ───────────────────────────── frames de RAW pelo Resolve (versão 1.14) ─────────────────────────────
# O ffmpeg não abre Canon RAW (.CRM). O Resolve Studio abre: num projeto só disso (DESCARGA_FRAMES), sem gerenciamento
# de cor, ele entrega o frame do meio em Canon Log 2, inteiro. Esse still fica em 00_RELATORIOS/frames/<rolo>/raw/, e a
# curva (ou a LUT .cube da fonte) e a janela entram depois, pelo mesmo caminho das outras câmeras.

PROJ_FRAMES = "DESCARGA_FRAMES"
RAW_TL = (1920, 1080)


def _caber(w: int | None, h: int | None) -> tuple[int, int]:
    """O tamanho (par) com que um quadro w × h cabe inteiro na timeline de stills."""
    W, H = RAW_TL
    if not w or not h:
        return W, H
    k = min(W / w, H / h)
    return int(w * k) // 2 * 2, int(h * k) // 2 * 2


def still_raw(pasta: Path, rolo: str, midia: Path) -> Path:
    return pasta / "frames" / rolo / "raw" / f"{midia.stem}.jpg"


def raw_da_diaria(cfg: dict, pastas_rel: list, diaria: str) -> list:
    """Os clipes RAW da diária que têm mídia no HD: rolo, mídia, duração, fps, tamanho e curva da fonte."""
    base, rolos = copia_completa(pastas_rel)
    out = []
    if not any(Path(c["arquivo"]).suffix.lower() in EXT_RAW for d in rolos for c in d["clipes"]):
        return out  # quase toda diária: não lê o XML de cada clipe à toa
    for r in folha_dados(base, diaria, cfg)["rolos"]:
        for c in r["clipes"]:
            m = Path(c["midia"]) if c["midia"] else None
            if m and m.suffix.lower() in EXT_RAW and m.is_file():
                out.append({"rolo": r["rolo"], "midia": m, "dur": c["dur"] or 0, "fps": fps_num(c["fps"]), "w": c["w"],
                            "h": c["h"], "curva": curva_da_fonte(r["fonte_cfg"], cfg)[0]})
    return out


def raw_pendentes(cfg: dict, pastas_rel: list, diaria: str) -> list:
    """Os clipes RAW que ainda não têm still em nenhuma das cópias."""
    return [c for c in raw_da_diaria(cfg, pastas_rel, diaria)
            if not any(still_raw(pz, c["rolo"], c["midia"]).is_file() for pz in pastas_rel)]


def frames_raw(cfg: dict, pastas_rel: list, diaria: str, progresso=None) -> list:
    """Garante o still em log e a miniatura de cada clipe RAW da diária em todas as cópias. Devolve os avisos; sem o
    Resolve, o resto da folha sai igual e o RAW fica sem imagem."""
    clipes, avisos = raw_da_diaria(cfg, pastas_rel, diaria), []
    fm = achar_ffmpeg()
    if not clipes or not fm:
        return avisos
    falta = raw_pendentes(cfg, pastas_rel, diaria)
    if falta:
        tmp = Path(tempfile.mkdtemp(prefix="descarga-raw-"))
        try:
            feitos, avisos = _stills_resolve(falta, tmp, progresso)
            for c, png in feitos:
                w, h = _caber(c["w"], c["h"])
                jpg = tmp / f"{c['rolo']}_{c['midia'].stem}.jpg"
                r = subprocess.run([fm, "-v", "error", "-y", "-i", str(png), "-vf", f"crop={w}:{h},format=yuvj444p",
                                    "-q:v", "1", str(jpg)], capture_output=True, text=True)
                if r.returncode != 0 or not jpg.is_file():
                    avisos.append(f"{c['midia'].stem}: o ffmpeg não leu o still do Resolve")
                    continue
                alvo = still_raw(pastas_rel[0], c["rolo"], c["midia"])
                alvo.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(jpg, alvo)
        except Falhou as ex:
            avisos.append(f"{pl(len(falta), 'clipe RAW', 'clipes RAW')} sem frame: {ex}")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
    mini = cfg.get("miniaturas", {})
    for c in clipes:
        tem = next((x for x in (still_raw(pz, c["rolo"], c["midia"]) for pz in pastas_rel) if x.is_file()), None)
        if not tem:
            continue
        w, h = _caber(c["w"], c["h"])
        for pz in pastas_rel:
            alvo = still_raw(pz, c["rolo"], c["midia"])
            if not alvo.is_file():
                alvo.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(tem, alvo)
            miniatura(fm, alvo, 0, pz / "frames" / c["rolo"] / f"{c['midia'].stem}.jpg", int(mini.get("largura", 480)),
                      c["curva"], mini.get("janela"), w, h, t=0, curva_de=c["midia"])
    if falta:
        for pz in pastas_rel:
            gerar_relatorio_diaria(pz, diaria, cfg)
    return avisos


def _stills_resolve(clipes: list, tmp: Path, progresso=None) -> tuple[list, list]:
    """O frame do meio de cada clipe, exportado pelo Resolve em log. Salva e fecha o projeto aberto, trabalha no
    DESCARGA_FRAMES e reabre o projeto de antes, aconteça o que acontecer."""
    if not _TRAVA_RESOLVE.acquire(blocking=False):
        raise Falhou("o Descarga já está usando o Resolve; espere terminar")
    try:
        r = conectar_resolve()
        pm = r.GetProjectManager()
        antes = pm.GetCurrentProject()
        nome = antes.GetName() if antes else None
        pagina = r.GetCurrentPage()
        if antes and antes.IsRenderingInProgress():
            raise Falhou("o Resolve está renderizando; espere terminar")
        if antes and nome != PROJ_FRAMES:
            if nome in (pm.GetProjectListInCurrentFolder() or []):
                if not pm.SaveProject():
                    raise Falhou(f"o Resolve não salvou o projeto {nome}; salve à mão e tente de novo")
            elif antes.GetTimelineCount() or antes.GetMediaPool().GetRootFolder().GetClipList() \
                    or antes.GetMediaPool().GetRootFolder().GetSubFolderList():
                raise Falhou(f"o projeto aberto no Resolve ({nome}) ainda não foi salvo; salve e tente de novo")
            else:
                nome = None  # projeto vazio, nunca salvo: não há o que reabrir
        avisos = []
        try:
            return _tirar_stills(pm, r, clipes, tmp, avisos, progresso), avisos
        finally:
            if nome and nome != PROJ_FRAMES:
                if pm.LoadProject(nome):
                    if pagina:
                        r.OpenPage(pagina)
                else:
                    avisos.append(f"não consegui reabrir o projeto {nome} no Resolve: abra pelo Project Manager "
                                  f"(ele foi salvo antes)")
    finally:
        _TRAVA_RESOLVE.release()


def _tirar_stills(pm, r, clipes: list, tmp: Path, avisos: list, progresso=None) -> list:
    prog = progresso or (lambda *_: None)
    prog("Tirando os RAW pelo Resolve", 0, len(clipes))
    proj = pm.GetCurrentProject()
    if not proj or proj.GetName() != PROJ_FRAMES:
        proj = pm.LoadProject(PROJ_FRAMES) or pm.CreateProject(PROJ_FRAMES)
    if not proj or proj.GetName() != PROJ_FRAMES:
        raise Falhou(f"o Resolve não abriu o projeto {PROJ_FRAMES} (há algum diálogo aberto nele?)")
    mp = proj.GetMediaPool()
    for k, v in (("timelineFrameRate", "24"), ("timelineResolutionWidth", str(RAW_TL[0])),
                 ("timelineResolutionHeight", str(RAW_TL[1])), ("colorScienceMode", "davinciYRGB"),
                 ("timelineInputResMismatchBehavior", "scaleToFit")):
        proj.SetSetting(k, v)
    if proj.GetSetting("colorScienceMode") != "davinciYRGB":
        raise Falhou(f"o projeto {PROJ_FRAMES} ficou com gerenciamento de cor ligado")
    itens, tl, feitos = [], None, []
    try:
        tl = mp.CreateEmptyTimeline(f"frames {dt.datetime.now():%y%m%d %H%M%S}")
        if not tl:
            raise Falhou("o Resolve não criou a timeline (há algum diálogo aberto nele?)")
        proj.SetCurrentTimeline(tl)
        postos = []
        for c in clipes:
            novo = mp.ImportMedia([str(c["midia"])])
            if not novo:
                avisos.append(f"{c['midia'].stem}: o Resolve não importou o RAW")
                continue
            itens += novo
            total = int(float(novo[0].GetClipProperty("Frames") or 0))
            n = int(c["dur"] * float(c["fps"]) / 2) if c["fps"] and c["dur"] else total // 2
            n = max(0, min(n, total - 2))
            ti = mp.AppendToTimeline([{"mediaPoolItem": novo[0], "startFrame": n, "endFrame": min(n + 24, total),
                                       "mediaType": 1}])
            if ti and ti[0]:
                postos.append((c, ti[0]))
            else:
                avisos.append(f"{c['midia'].stem}: o Resolve não pôs o RAW na timeline")
        r.OpenPage("color")
        time.sleep(1.5)
        for k, (c, ti) in enumerate(postos):
            tl.SetCurrentTimecode(tc_de_frames(ti.GetStart(), 24))
            time.sleep(0.8)  # o visor precisa chegar no quadro antes do still
            v = tl.GetCurrentVideoItem()
            png = tmp / f"still_{k:04d}.png"
            if v and v.GetName() == ti.GetName() and proj.ExportCurrentFrameAsStill(str(png)) and png.is_file():
                feitos.append((c, png))
            else:
                avisos.append(f"{c['midia'].stem}: o Resolve não exportou o frame")
            prog("Tirando os RAW pelo Resolve", k + 1, len(postos))
    finally:  # o projeto auxiliar fica vazio
        if tl:
            mp.DeleteTimelines([tl])
        if itens:
            mp.DeleteClips(itens)
        pm.SaveProject()
    return feitos


# ───────────────────────── DaVinci Resolve: bins + timeline sincronizada (versão 1.9) ─────────────────────────
# A diária entra no projeto aberto no Resolve Studio como o assistente faz à mão:
#   01-BRUTO/<diária>/<pasta da fonte>/<rolo>   (01-BRUTO/D03_261209/01_CAMERAS/CAM_A_FX3/A005)
#   02-ASSIST/<diária>                          timeline que começa em 00:00:00:00, cada clipe no seu TC:
#     V1… uma trilha por câmera · A… um bloco de trilhas mono por gravador (um canal do WAV em cada) · e uma trilha
#     estéreo por câmera com o áudio de câmera, ligado ao vídeo.
# Sync (regra do assistente, medida em diárias reais): forma de onda (mistura de todos os canais) contra o áudio
# de câmera, arredondando para o quadro MAIS PRÓXIMO; onde a onda falha (festa, música), o deslocamento dos clipes
# firmes do MESMO WAV (1.11: dentro de um WAV o desvio não anda, ele pula de um WAV para outro); sem irmão no WAV,
# dos clipes anterior e seguinte que casaram (com os dois, o meio do caminho: o relógio deriva); sem som direto,
# fica no TC. Nunca mexe em clipe que já estava na timeline, a não ser vídeo parado no TC cujo som chegou agora.

RESOLVE_LIB = "/Applications/DaVinci Resolve/DaVinci Resolve.app/Contents/Libraries/Fusion/fusionscript.so"
BIN_BRUTO, BIN_ASSIST = "01-BRUTO", "02-ASSIST"
SYNC_SR = 1000             # amostras por segundo na comparação (1 ms; a medida fica a 0,04 quadro da de 8 kHz)
SYNC_JANELA = 60.0         # segundos de áudio de câmera comparados (o meio do trecho em comum)
SYNC_MARGENS = (8.0, 30.0)  # procura ±8 s em volta do TC; se não casar, ±30 s (relógios que derivaram a noite toda)
SYNC_COEF, SYNC_FOLGA = 0.3, 2.0  # confiável: correlação ≥ 0,3 e o pico ≥ 2× o segundo melhor
# Relógio acertado à mão (sem Tentacle: câmera e gravador em free run, data e hora acertadas o mais perto possível).
# Quando uma câmera casa mal pelo TC, alguns clipes longos dela são procurados no som ±SYNC_RELOGIO, pelo envelope do
# som (volume a cada 10 ms); a diferença de relógio achada (e a deriva dela ao longo do dia) vira o ponto de partida
# do sync fino de cada clipe.
SYNC_RELOGIO = 600.0       # segundos para cada lado
SYNC_SR_GROSSO = 100       # amostras por segundo do envelope
SYNC_AMOSTRAS = 10         # clipes de câmera usados para achar o relógio
SYNC_JANELA_GROSSA = 40.0  # segundos de cada um
_TRAVA_RESOLVE = threading.Lock()


@functools.lru_cache(maxsize=1)
def _fusionscript():
    import importlib.machinery
    import importlib.util
    lib = os.environ.get("RESOLVE_SCRIPT_LIB") or RESOLVE_LIB
    if not Path(lib).is_file():
        raise Falhou("não achei o DaVinci Resolve neste Mac (em /Applications)")
    loader = importlib.machinery.ExtensionFileLoader("fusionscript", lib)
    spec = importlib.util.spec_from_file_location("fusionscript", lib, loader=loader)
    m = importlib.util.module_from_spec(spec)
    loader.exec_module(m)
    return m


def conectar_resolve():
    r = _fusionscript().scriptapp("Resolve")
    if not r:
        raise Falhou("o DaVinci Resolve Studio não respondeu. Abra o Resolve com o projeto (o gratuito não aceita "
                     "script de fora) e confira em Preferências › Sistema › Geral: \"Uso de scripts externos\" = Local")
    return r


def resolve_info() -> dict:
    if _TRAVA_RESOLVE.locked():  # nunca dois scripts ao mesmo tempo no Resolve
        return {"aberto": True, "ocupado": True, "versao": "", "projeto": None}
    try:
        r = conectar_resolve()
        p = r.GetProjectManager().GetCurrentProject()
        return {"aberto": True, "versao": r.GetVersionString(), "projeto": p.GetName() if p else None,
                "fps": p.GetSetting("timelineFrameRate") if p else None}
    except Falhou as e:
        return {"aberto": False, "erro": str(e)}


def _canais_gravador(nota: str, n: int) -> list:
    nomes = dict(re.findall(r"[sz]TRK(\d+)=([^\r\n]*)", nota or ""))
    if len(nomes) == n and set(nomes) != {str(i + 1) for i in range(n)}:  # MixPre: TRK3, TRK4… são as entradas
        nomes = {str(i + 1): nomes[k] for i, k in enumerate(sorted(nomes, key=int))}
    return [nomes.get(str(i + 1), "").strip() or f"{i + 1}" for i in range(n)]


def midia_diaria(pasta_dia: Path, cfg: dict) -> list:
    """Clipes de câmera e de som da diária, pelos relatórios do Descarga (só o que está no HD)."""
    out = []
    for d in rolos_da_pasta(pasta_dia / PASTA_REL):
        en = d["entrada"]
        tipo = _tipo_rolo(d, cfg)
        if tipo not in ("camera", "som"):
            continue
        f = next((x for x in cfg.get("fontes", []) if x["id"] == en["fonte"]), None)
        base = pasta_do_rolo(pasta_dia, d, cfg)
        if base is None:
            continue
        eq_rolo = equipe_rolo(en, cfg)
        eq_clipes = {} if tipo != "som" or origem_equipe(en) == "manual" else (en.get("equipe_som_clipes") or {})
        curto = ((f or {}).get("nome") or en.get("fonte_nome") or en["fonte"]).split(" · ")[0].strip()
        for c in d["clipes"]:
            m = c.get("meta") or {}
            if m.get("tipo") != ("video" if tipo == "camera" else "audio") or not m.get("tc_in"):
                continue
            arq = base / c["arquivo"]
            if not arq.is_file():
                continue
            if tipo == "camera":
                fps = float(fps_num(m.get("fps")) or 24)
            else:
                sp = re.search(r"[sz]SPEED=([\d.]+)", m.get("nota_gravador") or "")
                fps = float(sp.group(1)) if sp else 0.0  # 0 = o fps da timeline
            out.append({"nome": arq.name, "arq": arq, "rolo": en["rolo"], "fonte": en["fonte"], "curto": curto,
                        "equipe": (eq_clipes.get(arq.name) or [eq_rolo])[0],
                        "equipes": list(eq_clipes.get(arq.name) or [eq_rolo]),
                        "tipo": tipo, "bin": list(base.relative_to(pasta_dia).parts), "tc": m["tc_in"], "fps": fps,
                        "dur": float(m.get("duracao") or 0), "canais": int(m.get("canais") or 0),
                        "largura": int(m.get("largura") or 0), "altura": int(m.get("altura") or 0),
                        "bits": int(m.get("bits") or 0), "taxa": int(m.get("taxa") or 0),
                        "audio_cam": int(m.get("audio_canais") or 0) if tipo == "camera" else 0,
                        "pistas": _canais_gravador(m.get("nota_gravador"), int(m.get("canais") or 0))})
    out.sort(key=lambda x: (x["tipo"], x["fonte"], x["rolo"], x["nome"]))
    return out


def _tc_seg(tc: str, fps: float) -> float:
    h, m, s, f = [int(x) for x in re.split(r"[:;.]", tc)]
    return h * 3600 + m * 60 + s + f / max(round(fps), 1)


def _tc_quadros(tc: str, fps: float, base: int) -> int:
    """TC do clipe em quadros da timeline (base = fps nominal da timeline)."""
    h, m, s, f = [int(x) for x in re.split(r"[:;.]", tc)]
    return ((h * 60 + m) * 60 + s) * base + round(f * base / max(round(fps or base), 1))


# --- a forma de onda ---

def _audio_mono(ff: str, arq: str, ini: float, dur: float, envelope: bool = False) -> list:
    filtro = (["-af", "aresample=8000,aformat=channel_layouts=mono,highpass=f=200,aeval=abs(val(0)),lowpass=f=20,"
                      f"aresample={SYNC_SR_GROSSO}"] if envelope else ["-ac", "1", "-ar", str(SYNC_SR)])
    r = subprocess.run([ff, "-v", "error", "-ss", f"{max(ini, 0):.4f}", "-t", f"{dur:.4f}", "-i", arq, "-vn",
                        *filtro, "-f", "f32le", "-"], capture_output=True, timeout=600)
    a = array.array("f")
    a.frombytes(r.stdout[: len(r.stdout) // 4 * 4])
    return list(a)


@functools.lru_cache(maxsize=1)
def _vdsp():
    """A correlação da biblioteca de sinal do macOS (Accelerate), ou None: fora do Mac, ou com DESCARGA_SYNC=python, a conta
    é a FFT em Python, que dá as mesmas respostas mais devagar."""
    import ctypes
    if os.environ.get("DESCARGA_SYNC") == "python":
        return None
    try:
        f = ctypes.CDLL("/System/Library/Frameworks/Accelerate.framework/Accelerate").vDSP_convD
    except (OSError, AttributeError):
        return None
    p, n = ctypes.c_void_p, ctypes.c_long
    f.argtypes, f.restype = [p, n, p, n, p, n, ctypes.c_ulong, ctypes.c_ulong], None
    return f


@functools.lru_cache(maxsize=32)
def _giros(n: int) -> list:
    return [cmath.exp(-2j * math.pi * k / n) for k in range(n // 2)]


def _fft(x: list) -> list:
    if len(x) == 1:
        return x
    p, i = _fft(x[::2]), list(map(operator.mul, _giros(len(x)), _fft(x[1::2])))
    return list(map(operator.add, p, i)) + list(map(operator.sub, p, i))


def _produtos(c: list, x: list) -> list:
    """Soma de c·x em cada posição em que c cabe inteiro dentro de x."""
    L, val = len(c), len(x) - len(c) + 1
    if _vdsp():
        c, x, r = array.array("d", c), array.array("d", x), array.array("d", bytes(8 * val))
        _vdsp()(x.buffer_info()[0], 1, c.buffer_info()[0], 1, r.buffer_info()[0], 1, val, L)
        return r
    n = 1
    while n < len(x):  # só as posições em que c cabe em x: ali a correlação circular não dá a volta
        n <<= 1
    # x e c numa FFT só, como parte real e imaginária; a volta sai por outra FFT direta, lida de trás para a frente
    f = _fft(list(map(complex, x + [0.0] * (n - len(x)), c[::-1] + [0.0] * (n - L))))
    r = _fft([(a * a - (b * b).conjugate()) / 4j for a, b in zip(f, f[:1] + f[:0:-1])])
    return [r[-(p + L - 1)].real / n for p in range(val)]


def _correlacionar(c: list, x: list, sr: int = SYNC_SR) -> tuple:
    """Onde o trecho c casa melhor dentro de x: (posição em amostras, correlação normalizada, folga)."""
    if len(c) < sr or len(x) < len(c):
        return 0.0, 0.0, 0.0
    mc, mx = sum(c) / len(c), sum(x) / len(x)
    c = [v - mc for v in c]
    nc = math.sqrt(sum(v * v for v in c)) or 1.0
    c, x = [v / nc for v in c], [v - mx for v in x]
    if not any(c) or not any(x):  # silêncio digital
        return 0.0, 0.0, 0.0
    L, val = len(c), len(x) - len(c) + 1
    r = _produtos(c, x)
    acc = [0.0]
    for v in x:
        acc.append(acc[-1] + v * v)
    coef = [abs(r[p]) / math.sqrt(max(acc[p + L] - acc[p], 1e-18)) for p in range(val)]
    p = max(range(val), key=coef.__getitem__)
    perto = max(sr // 5, 2)
    folga = coef[p] / max(coef[:max(p - perto, 0)] + coef[p + perto + 1:] + [1e-9])
    frac = 0.0
    if 0 < p < val - 1:
        a, b, d = coef[p - 1], coef[p], coef[p + 1]
        den = a - 2 * b + d
        frac = 0.5 * (a - d) / den if den else 0.0
    return p + frac, coef[p], folga


def _sync_um(args: tuple) -> tuple:
    """O áudio de um trecho do clipe de câmera procurado no WAV, ±margem em volta de onde a régua da timeline diz que
    ele está. Devolve (δ em segundos: quanto mais tarde ele aparece no WAV, correlação, folga)."""
    ff, cam, t_ini, L, wav, u_ini, margem = args
    try:
        c = _audio_mono(ff, cam, t_ini, L)
        ini_w = u_ini - margem
        m_ef = margem + min(ini_w, 0)
        x = _audio_mono(ff, wav, max(ini_w, 0), L + margem + m_ef)
        p, coef, folga = _correlacionar(c, x)
        return round(p / SYNC_SR - m_ef, 5), round(coef, 3), round(folga, 2)
    except Exception:  # noqa: BLE001  (um arquivo ruim não derruba a diária: o clipe fica "não casou")
        return 0.0, 0.0, 0.0


def _sync_bruto(args: tuple) -> tuple:
    """Envelope de um trecho de câmera procurado num pedaço longo de WAV: (segundos dentro do pedaço, coef, folga)."""
    ff, cam, t_ini, L, wav, u_ini, dur_x = args
    try:
        c = _audio_mono(ff, cam, t_ini, L, envelope=True)
        x = _audio_mono(ff, wav, u_ini, dur_x, envelope=True)
        p, coef, folga = _correlacionar(c, x, SYNC_SR_GROSSO)
        return round(p / SYNC_SR_GROSSO, 3), round(coef, 3), round(folga, 2)
    except Exception:  # noqa: BLE001
        return 0.0, 0.0, 0.0


def _rodar_paralelo(tarefas: list, progresso=None, fn=_sync_um) -> list:
    """As medidas na ordem das tarefas, até oito ao mesmo tempo: em threads com o Accelerate, que roda fora do Python, e em
    processos com a FFT em Python."""
    out, n = [], max(1, min(8, (os.cpu_count() or 2) - 1))

    def juntar(medidas) -> None:
        for m in medidas:
            out.append(m)
            if progresso:
                progresso(len(out), len(tarefas))
    if _vdsp() or not tarefas:
        with ThreadPoolExecutor(n) as ex:
            juntar(ex.map(fn, tarefas))
        return out
    try:
        with ProcessPoolExecutor(n, mp_context=multiprocessing.get_context("spawn")) as ex:
            juntar(ex.map(fn, tarefas))
    except Exception:  # noqa: BLE001  (sem processos à parte: um por vez, mais devagar)
        juntar(map(fn, tarefas[len(out):]))
    return out


def _desvio_em(rel: dict, p0: float) -> float:
    """Diferença de relógio (segundos: o som vem tanto depois) no quadro p0, interpolada entre as amostras."""
    am = rel["amostras"]
    if p0 <= am[0][0]:
        return am[0][1]
    if p0 >= am[-1][0]:
        return am[-1][1]
    for (t0, d0), (t1, d1) in zip(am, am[1:]):
        if t0 <= p0 <= t1:
            return d0 + (d1 - d0) * (p0 - t0) / max(t1 - t0, 1)
    return am[-1][1]


def achar_relogio(cams: list, wavs: list, fps_tl: float, ff: str, progresso=None) -> dict | None:
    """Câmera sem TC casado com o gravador: acha o gravador dela e a diferença de relógio ao longo do dia.
    {"som": fonte, "amostras": [(quadro p0, segundos)], "achados": n, "tentados": n} ou None."""
    cs = sorted((c for c in cams if c["audio_cam"] and c["dur"] >= 8), key=lambda c: c["p0"])
    if not cs:
        return None
    n = min(SYNC_AMOSTRAS, len(cs))
    amostra = [max(cs[i * len(cs) // n:(i + 1) * len(cs) // n], key=lambda c: c["dur"]) for i in range(n)]
    R = SYNC_RELOGIO * fps_tl
    tarefas, quem = [], []
    for c in amostra:
        L = min(c["dur"], SYNC_JANELA_GROSSA)
        t_c = (c["dur"] - L) / 2
        pc = c["p0"] + t_c * fps_tl
        for w in wavs:
            fim_w = w["p"] + w["dur"] * fps_tl
            if fim_w < pc - R or w["p"] > pc + R + L * fps_tl:
                continue
            u0 = max(0.0, (pc - R - w["p"]) / fps_tl)
            u1 = min(w["dur"], (pc + R - w["p"]) / fps_tl + L)
            if u1 - u0 >= L:
                tarefas.append((ff, str(c["arq"]), t_c, L, str(w["arq"]), u0, u1 - u0))
                quem.append((c, w, u0, pc))
    medidas = _rodar_paralelo(tarefas, progresso and (lambda k, t: progresso("procurando o relógio do som "
                                                                               f"(±{SYNC_RELOGIO / 60:g} min)", k, t)),
                              fn=_sync_bruto)
    melhor = {}  # (fonte do som, clipe) → (coef, desvio)
    for (c, w, u0, pc), (pos, coef, folga) in zip(quem, medidas):
        if coef < SYNC_COEF or folga < SYNC_FOLGA:
            continue
        desvio = (w["p"] + (u0 + pos) * fps_tl - pc) / fps_tl
        k = (w["fonte"], c["nome"])
        if k not in melhor or coef > melhor[k][0]:
            melhor[k] = (coef, desvio, c["p0"])
    por_som = {}
    for (fs, _), (coef, desvio, p0) in melhor.items():
        por_som.setdefault(fs, []).append((p0, desvio, coef))
    escolha = None
    for fs, am in por_som.items():
        # fica a amostra que outra confirma: mesma diferença a 1 s (+0,2 % do tempo entre elas, a deriva de fps)
        bons = [a for a in am if any(b is not a and abs(a[1] - b[1]) <= 1.0 + 0.002 * abs(a[0] - b[0]) / fps_tl
                                     for b in am)]
        if len(bons) >= 2 and (escolha is None or (len(bons), sum(b[2] for b in bons)) > escolha[0]):
            escolha = ((len(bons), sum(b[2] for b in bons)), fs, sorted((b[0], b[1]) for b in bons))
    if not escolha:
        return None
    return {"som": escolha[1], "amostras": escolha[2], "achados": escolha[0][0], "tentados": len(amostra)}


def medir_sync_diaria(clipes: list, fps_tl: float, progresso=None) -> tuple:
    """({câmera: {wav, quadros, coef, folga, ok}}, {fonte da câmera: relógio achado}). Tudo na régua da timeline: cada
    clipe traz p0 (quadro do TC dele na timeline, como o Resolve põe), p (onde está agora; WAV que o assistente arrastou
    conta) e r (quadros da timeline por segundo do arquivo). quadros = deslocamento do vídeo em relação ao TC dele, com
    o WAV no TC dele."""
    ff = achar_ffmpeg()
    if not ff:
        raise Falhou("a sincronização precisa do ffmpeg (o mesmo dos frames)")
    wavs = [w for w in clipes if w["tipo"] == "som" and w.get("p") is not None]
    cams = [c for c in clipes if c["tipo"] == "camera"]

    def passe(lista: list, relogios: dict) -> dict:
        cands = {}
        for c in lista:
            rel = relogios.get(c["fonte"])
            desvio = _desvio_em(rel, c["p0"]) * fps_tl if rel else 0.0
            a0 = c["p0"] + desvio
            b0 = a0 + c["dur"] * c["r"]
            lst = []
            for w in wavs:
                if rel and w["fonte"] != rel["som"]:
                    continue
                a, b = max(a0, w["p"]), min(b0, w["p"] + w["dur"] * fps_tl)
                if (b - a) / fps_tl >= 2:
                    lst.append(((b - a) / fps_tl, w, a, b))
            lst.sort(key=lambda x: -x[0])
            cands[c["nome"]] = (c, lst[:3], desvio)
        res = {n: {"wav": None} for n in cands}
        pend = [n for n, (c, lst, dv) in cands.items() if c["audio_cam"] and lst]
        for margem in SYNC_MARGENS:
            tarefas, quem = [], []
            for n in pend:
                c, lst, dv = cands[n]
                for sob, w, a, b in lst:
                    # folga nas bordas do trecho em comum: o som pode estar um pouco antes do começo do WAV
                    L = min(sob - 2 * min(2.0, sob / 4), SYNC_JANELA)
                    meio = (a + b) / 2
                    tarefas.append((ff, str(c["arq"]), (meio - dv - c["p0"]) / c["r"] - L / 2, L, str(w["arq"]),
                                    (meio - w["p"]) / fps_tl - L / 2, margem))
                    quem.append((n, w, dv))
            msg = f"medindo a forma de onda (±{margem:g} s)"
            medidas = _rodar_paralelo(tarefas, progresso and (lambda k, t, msg=msg: progresso(msg, k, t)))
            for (n, w, dv), (delta, coef, folga) in zip(quem, medidas):
                ok = coef >= SYNC_COEF and folga >= SYNC_FOLGA
                atual = res[n]
                if atual.get("wav") is None or (ok, coef) > (atual["ok"], atual["coef"]):
                    res[n] = {"wav": w["nome"], "quadros": round(dv + delta * fps_tl - (w["p"] - w["p0"]), 3),
                              "coef": coef, "folga": folga, "ok": ok, "margem": margem}
            pend = [n for n in pend if not res[n].get("ok")]
            if not pend:
                break
        for n, (c, lst, dv) in cands.items():  # sem áudio de câmera, mas com WAV em comum: vai pelo vizinho
            if res[n]["wav"] is None and lst:
                res[n] = {"wav": lst[0][1]["nome"], "quadros": 0.0, "coef": 0.0, "folga": 0.0, "ok": False}
            if lst:  # o WAV que o clipe mais cobre: é dele o desvio que vale quando a onda falha
                res[n]["sob"] = lst[0][1]["nome"]
        return res

    res = passe(cams, {})
    relogios = {}
    for fonte in sorted({c["fonte"] for c in cams}):
        com_som = [c for c in cams if c["fonte"] == fonte and c["audio_cam"] and c["dur"] >= 2]
        casou = [c for c in com_som if res[c["nome"]].get("ok")]
        if len(com_som) >= 2 and len(casou) < len(com_som) / 2:  # o TC não diz onde está o som desta câmera
            r = achar_relogio([c for c in cams if c["fonte"] == fonte], wavs, fps_tl, ff, progresso)
            if r:
                relogios[fonte] = r
    if relogios:
        res2 = passe([c for c in cams if c["fonte"] in relogios], relogios)
        som_wav = {w["nome"]: w["fonte"] for w in wavs}
        for n, m in res2.items():  # com o relógio achado, o TC não vale: fica a segunda passada (salvo um casamento
            atual = res.get(n) or {}  # confiável da primeira que a segunda não conseguiu)
            fonte_c = next((c["fonte"] for c in cams if c["nome"] == n), None)
            outro = atual.get("wav") and not m.get("wav") and fonte_c in relogios and \
                som_wav.get(atual["wav"]) != relogios[fonte_c]["som"]
            # (outro: o relógio é do gravador de uma equipe; este clipe estava com o da outra, como uma CAM A
            # que de tarde gravou com o Som 2 e de noite com o Som 1. Fica o WAV da primeira passada.)
            if not (atual.get("ok") and not m.get("ok")) and not outro:
                res[n] = m
    return res, relogios


def pastas_rel_montadas(cfg: dict, pasta_rel: Path, diaria: str) -> list:
    """Esta cópia de 00_RELATORIOS da diária e as dos outros HDs montados que têm o projeto."""
    out = [pasta_rel]
    for v in sorted(Path("/Volumes").glob("*")) if MAC else []:
        x = v / cfg["pasta"] / diaria / PASTA_REL
        try:
            if x.is_dir() and x.resolve() != pasta_rel.resolve():
                out.append(x)
        except OSError:
            pass
    return out


def equipes_pela_onda(cfg: dict, pastas_rel: list, diaria: str, progresso=None, refazer: bool = True,
                      gravar: bool = True) -> dict:
    """Com que equipe vai cada WAV: a das câmeras que casam com ele na forma de onda. A câmera manda: o cartão de
    câmera fica na equipe dele, e o som vai atrás. Numa diária real, de tarde a equipe 1 (CAM A) gravou com o Som 2 e a
    equipe 2 (CAM B) com o Som 1; de noite cada uma voltou ao seu som. WAV que nenhuma câmera casou vai com o WAV do
    mesmo gravador mais perto no tempo que casou (antes disso, se no horário dele só grava câmera sem som casado de
    uma equipe, vai para ela); se o gravador não casou com nada, fica com a equipe dele. Um WAV
    que casa com câmeras das duas equipes vai para as duas timelines. Grava em cada cópia do relatório do cartão de
    som (entrada.equipe_som_clipes = {WAV: [equipes]}). Cartão de som trocado à mão não segue a câmera.
    refazer=False só mede se algum cartão de som ainda não foi medido."""
    progresso = progresso or (lambda *a: None)
    base, lidos = copia_completa(pastas_rel)
    clipes = midia_diaria(base.parent, cfg)
    rolos = {r["entrada"]["rolo"]: r for r in lidos}
    eqs = {c["equipe"] for c in clipes if c["equipe"]}
    som_rolos = sorted({c["rolo"] for c in clipes if c["tipo"] == "som"})
    saida = {"rolos": {}, "sons": {}, "excecoes": [], "medido": False}
    if len(eqs) < 2 or not som_rolos or not any(c["tipo"] == "camera" for c in clipes):
        saida["msg"] = "a diária é de uma equipe só: nada a separar"
        return saida
    velhas = ("equipe_onda", "equipe_onda_votos", "equipe_onda_clipes")  # da 1.13 de antes: a onda mudava a câmera

    def limpar_velhas(d):
        tinha = [k for k in velhas if k in d["entrada"]]
        for k in tinha:
            del d["entrada"][k]
        return bool(tinha)

    def levar(sons: dict, trocar: bool) -> None:
        """Grava {cartão de som: {WAV: equipes}} em todas as cópias do relatório; sem trocar, só onde falta."""
        for pz in pastas_rel if gravar else []:
            mudou = trocar
            for r in rolos:
                d = ler_json(pz / f"{r}.json", None)
                if not d or "entrada" not in d:
                    continue
                m = limpar_velhas(d)
                if r in sons and (trocar or "equipe_som_clipes" not in d["entrada"]):
                    d["entrada"]["equipe_som_clipes"] = sons[r]
                    m = True
                if m:
                    gravar_json(pz / f"{r}.json", d)
                    mudou = True
            if mudou:
                gerar_relatorio_diaria(pz, diaria, cfg)

    if not refazer and all("equipe_som_clipes" in rolos[r]["entrada"] for r in som_rolos):
        # o outro HD não estava montado quando mediu: leva a decisão, sem medir
        levar({r: rolos[r]["entrada"]["equipe_som_clipes"] for r in som_rolos}, False)
        saida["msg"] = "já medido"
        return saida
    fps_tl = float(fps_num(str((cfg.get("especificacao", {}).get("video") or {}).get("fps") or "24")) or 24)
    b = round(fps_tl)
    for c in clipes:  # a régua pelo TC do relatório (sem o Resolve): basta para saber quem casa com quem
        c["p0"] = c["p"] = _tc_quadros(c["tc"], c["fps"] or b, b)
        c["r"] = fps_tl
    progresso("medindo cada câmera contra os gravadores das duas equipes", None, None)
    med, _ = medir_sync_diaria(clipes, fps_tl, progresso)
    casou = {}  # WAV → equipes das câmeras que casaram firme com ele
    livres = []  # câmeras que não casaram com som nenhum: (início, fim, equipe), em quadros pelo TC
    for c in clipes:
        m = med.get(c["nome"]) or {}
        if c["tipo"] == "camera" and m.get("ok") and m.get("wav") and c["equipe"]:
            casou.setdefault(m["wav"], set()).add(c["equipe"])
        elif c["tipo"] == "camera" and c["equipe"]:
            livres.append((c["p0"], c["p0"] + c["dur"] * fps_tl, c["equipe"]))
    eqs_cam = ordem_equipes(c["equipe"] for c in clipes if c["tipo"] == "camera" and c["equipe"])
    for r in som_rolos:
        wavs = sorted((c for c in clipes if c["tipo"] == "som" and c["rolo"] == r), key=lambda c: c["p0"])
        en = rolos[r]["entrada"]
        proprio = equipe_rolo(en, cfg)
        firmes = [(c["p0"], c["p0"] + c["dur"] * fps_tl, ordem_equipes(casou[c["nome"]])) for c in wavs
                  if c["nome"] in casou]
        por_wav = {}
        for c in wavs:
            a, z = c["p0"], c["p0"] + c["dur"] * fps_tl
            junto = ordem_equipes(q for i, f, q in livres if i < z and f > a)
            if c["nome"] in casou:
                e = ordem_equipes(casou[c["nome"]])
            elif len(junto) == 1:  # no horário dele só grava câmera (sem som casado) de uma equipe: é dela
                e = junto       # (um WAV do Som 1 com a CAM A da equipe 1, de noite)
            elif firmes:  # senão, com o WAV do mesmo gravador mais perto no tempo que casou
                e = min(firmes, key=lambda f: max(f[0] - z, a - f[1], 0))[2]
            else:
                e = [proprio] if proprio or len(eqs_cam) != 1 else eqs_cam
            por_wav[c["nome"]] = e
        conta = Counter(e for x in por_wav.values() for e in x)
        saida["rolos"][r] = {"equipe": proprio, "fonte": en["fonte_nome"], "manual": origem_equipe(en) == "manual",
                             "wavs": dict(conta), "casados": sum(1 for c in wavs if c["nome"] in casou),
                             "clipes": por_wav}
        saida["sons"].update(por_wav)
        for e in ordem_equipes(e for x in por_wav.values() for e in x if e != proprio):
            nomes = [Path(n).stem for n, x in por_wav.items() if e in x]
            saida["excecoes"].append(f"{en['fonte_nome']} ({r}): {len(nomes)} WAV na timeline da "
                                     f"{rot_equipe(e).lower()} (casam com a câmera dela, ou estão no horário dela) "
                                     f"({', '.join(nomes[:4])}{'…' if len(nomes) > 4 else ''})")
    levar({r: x["clipes"] for r, x in saida["rolos"].items()}, True)
    saida["medido"], saida["gravado"] = True, gravar
    return saida


def planejar_sync(clipes: list, medidas: dict, desl_wav: dict) -> dict:
    """{câmera: (deslocamento em quadros em relação ao TC, motivo)}. desl_wav: deslocamento atual de cada WAV na
    timeline (0 se ainda não está ou se está no TC)."""
    perto = lambda v: int(math.floor(v + 0.5))  # noqa: E731  (quadro mais próximo; ,5 vai para cima)
    fonte_wav = {w["nome"]: w["fonte"] for w in clipes if w["tipo"] == "som"}
    grupos = {}
    for c in clipes:
        if c["tipo"] != "camera":
            continue
        m = medidas.get(c["nome"]) or {}
        if m.get("wav"):
            grupos.setdefault((c["fonte"], fonte_wav.get(m["wav"])), []).append(c)
    plano = {c["nome"]: (0, "sem som") for c in clipes if c["tipo"] == "camera"}
    for g in grupos.values():
        g.sort(key=lambda c: (c["rolo"], c["nome"]))
        t, dia, ant = [], 0.0, None
        for c in g:  # hora corrida, atravessando a meia-noite
            s = _tc_seg(c["tc"], c["fps"]) + dia
            if ant is not None and s < ant - 12 * 3600:
                dia += 24 * 3600
                s += 24 * 3600
            t.append(s)
            ant = s
        bons = [(t[i], medidas[c["nome"]]["quadros"]) for i, c in enumerate(g) if medidas[c["nome"]].get("ok")]
        # Dentro de um mesmo WAV o desvio quase não anda (medido: ≤ 0,13 quadro em até 14 clipes, com Tentacle); ele
        # pula de um WAV para outro (o Resolve arredonda o começo de cada WAV ao segundo). Então o clipe que não casou
        # vai primeiro pelos irmãos firmes do mesmo WAV e do mesmo fps de câmera; só sem irmão, pelos vizinhos do dia.
        wav_de = lambda c: (medidas[c["nome"]]["wav"] if medidas[c["nome"]].get("ok")  # noqa: E731
                            else medidas[c["nome"]].get("sob") or medidas[c["nome"]]["wav"])
        chave = lambda c: (wav_de(c), round(float(c["fps"] or 0), 2))  # noqa: E731
        irmaos = {}
        for i, c in enumerate(g):
            if medidas[c["nome"]].get("ok"):
                irmaos.setdefault(chave(c), []).append((t[i], medidas[c["nome"]]["quadros"]))
        # deriva entre relógios (quadros por segundo): mediana das inclinações entre irmãos a 1 min ou mais, que não
        # atravessam o pulo de um WAV para outro. Com Tentacle dá ~0; em free run com fps diferente, ~0,1 %.
        incl = sorted((q1 - q0) / (t1 - t0) for s in irmaos.values() for (t0, q0), (t1, q1) in zip(s, s[1:])
                      if t1 - t0 >= 60)
        deriva = incl[len(incl) // 2] if incl else 0.0
        for i, c in enumerate(g):
            m = medidas[c["nome"]]
            dw = desl_wav.get(m["wav"], 0)
            if m.get("ok"):
                plano[c["nome"]] = (dw + perto(m["quadros"]), "medido")
                continue
            s = irmaos.get(chave(c))
            if s:
                a = [b for b in s if b[0] <= t[i]]
                d = [b for b in s if b[0] > t[i]]
                if a and d and d[0][0] > a[-1][0]:
                    (t0, q0), (t1, q1) = a[-1], d[0]
                    q = q0 + (q1 - q0) * (t[i] - t0) / (t1 - t0)
                else:
                    t0, q0 = a[-1] if a else d[0]
                    q = q0 + deriva * (t[i] - t0)
                plano[c["nome"]] = (desl_wav.get(wav_de(c), 0) + perto(q), "mesmo WAV")
                continue
            a = [b for b in bons if b[0] <= t[i]]
            d = [b for b in bons if b[0] > t[i]]
            if not a and not d:
                plano[c["nome"]] = (dw, "sem referência (no TC)")
                continue
            if a and d and d[0][0] > a[-1][0]:  # os dois lados: o meio do caminho (o relógio deriva)
                (t0, q0), (t1, q1) = a[-1], d[0]
                q = q0 + (q1 - q0) * (t[i] - t0) / (t1 - t0)
                plano[c["nome"]] = (dw + perto(q), "vizinhos")
            else:
                plano[c["nome"]] = (dw + perto((a[-1] if a else d[0])[1]), "vizinho")
    return plano


# --- o Resolve ---

def _pasta_bin(mp, caminho: list, criar: bool = True):
    f = mp.GetRootFolder()
    for nome in caminho:
        sub = next((s for s in (f.GetSubFolderList() or []) if s.GetName() == nome), None)
        if sub is None:
            if not criar:
                return None
            sub = mp.AddSubFolder(f, nome)
            if not sub:
                raise Falhou(f"o Resolve não criou a bin {'/'.join(caminho)}")
        f = sub
    return f


def _caminho_mp(item) -> str:
    try:
        return item.GetClipProperty("File Path") or ""
    except Exception:  # noqa: BLE001
        return ""


def _chave_midia(p: str) -> str:
    """O arquivo sem o HD: projeto/diária/…/arquivo. Os HDs são cópias iguais; o mesmo clipe importado pelo HD 1 não pode
    entrar de novo quando o app lê do HD 2."""
    p = unicodedata.normalize("NFC", p or "")
    m = re.search(r"/([^/]+/D\d+_\d{6}/.+)$", p)
    return m.group(1) if m else p


def _chave_mp(item) -> str:
    return _chave_midia(_caminho_mp(item))


CORES_GRAVADOR = ["Orange", "Teal", "Pink", "Yellow", "Violet", "Lime"]  # cor do clipe de som, pela ordem das fontes
RE_FUNCAO = re.compile(r"(MIX|BOOM|LAV|EXTRA)(?: (L|R))?(?: (\d+))?")


def _funcao_canal(nome: str) -> str:
    """O papel de um canal do gravador pelo nome que ele gravou no iXML: MIX L/R (TrL/TrR do Zoom, Mix L/R), BOOM,
    LAV (lapela: LAV_ANA, Bruno, Dj carla: nome de gente é lapela) ou EXTRA (canal sem nome, só o número)."""
    low = re.sub(r"[\s_-]+", " ", (nome or "").lower()).strip()
    if not low or re.fullmatch(r"\d+", low):
        return "EXTRA"
    if re.fullmatch(r"(tr|mix|main)? ?(l|r|left|right)|tr|main mix", low) or low.startswith("mix"):
        if re.search(r"(^| |tr|mix)(l|left)$", low):
            return "MIX L"
        if re.search(r"(^| |tr|mix)(r|right)$", low):
            return "MIX R"
        return "MIX"
    if re.search(r"boom|vara|shotgun", low):
        return "BOOM"
    return "LAV"


def _canais_por_funcao(pistas: list) -> list:
    """[(canal, trilha)] de um WAV: o 1º boom vai para BOOM, o 2º para BOOM 2; lapelas em LAV 1, LAV 2… na ordem dos
    canais; canais sem nome em EXTRA 1, EXTRA 2…"""
    out, cont = [], Counter()
    for k, p in enumerate(pistas):
        f = _funcao_canal(p)
        cont[f] += 1
        i = cont[f]
        out.append((k + 1, f"{f} {i}" if f in ("LAV", "EXTRA") or i > 1 else f))
    return out


def _chave_lav(nome: str) -> str:
    low = re.sub(r"[\s_-]+", "", (nome or "").lower())
    return re.sub(r"^lav", "", low) or low


def _plano_canais(sons: list, fixos: dict | None = None) -> dict:
    """{WAV: [(canal, trilha)]} de uma timeline. Cada lapela fica na mesma LAV a timeline toda, pelo nome da pessoa
    (LAV_ANA, Bruno): quem aparece pela primeira vez pega a primeira LAV livre naquele WAV. fixos: {pessoa: nº da
    LAV} de uma timeline que já tem som."""
    fixos = dict(fixos or {})
    plano = {}
    for c in sorted(sons, key=lambda c: (c.get("p0", 0), c["nome"])):
        pistas = c["pistas"][:c["canais"]]
        out = _canais_por_funcao(pistas)
        usados, falta = set(), []
        for i, ((k, t), p) in enumerate(zip(out, pistas)):
            if t.startswith("LAV "):
                n = fixos.get(_chave_lav(p))
                if n is not None and n not in usados:
                    usados.add(n)
                    out[i] = (k, f"LAV {n}")
                else:
                    falta.append((i, k, _chave_lav(p), n is None))
        for i, k, ch, nova in falta:
            n = 1
            while n in usados:
                n += 1
            usados.add(n)
            if nova:
                fixos[ch] = n
            out[i] = (k, f"LAV {n}")
        plano[c["nome"]] = out
    return plano


def _ordem_trilha(nome: str) -> tuple:
    m = RE_FUNCAO.fullmatch(nome)
    n = int(m.group(3) or 1)
    lado = {"L": 0, "R": 1}.get(m.group(2), 2)
    f = ["MIX", "BOOM", "LAV", "EXTRA"].index(m.group(1))
    return (f, n, lado)


def _desviar_ocupadas(plano: dict, sons: list, fps: float, ocupadas: dict | None = None) -> dict:
    """Dois gravadores ao mesmo tempo na mesma equipe: o segundo WAV vai para as trilhas seguintes (MIX L 2, BOOM 2,
    LAV 3…) em vez de ser recusado. ocupadas: {trilha: [(ini, fim)]} do que já está na timeline."""
    oc = {k: list(v) for k, v in (ocupadas or {}).items()}
    out = {}
    for c in sorted(sons, key=lambda c: (c.get("p0", 0), c["nome"])):
        ini = c.get("p0", 0)
        fim = ini + math.ceil(c["dur"] * fps) + 2
        usadas, novo = set(), []
        for canal, nome in plano[c["nome"]]:
            m = RE_FUNCAO.fullmatch(nome)
            raiz = m.group(1) + (f" {m.group(2)}" if m.group(2) else "")
            n = int(m.group(3) or 1)
            while nome in usadas or any(a < fim and ini < b for a, b in oc.get(nome, [])):
                n += 1
                nome = f"{raiz} {n}"
            usadas.add(nome)
            novo.append((canal, nome))
        for _, nome in novo:
            oc.setdefault(nome, []).append((ini, fim))
        out[c["nome"]] = novo
    return out


def _cor_gravador(cfg: dict, fonte: str) -> str:
    sons = [f["id"] for f in cfg.get("fontes", []) if f.get("tipo") == "som"]
    sons = sons or sorted({fonte})
    return CORES_GRAVADOR[(sons.index(fonte) if fonte in sons else len(sons)) % len(CORES_GRAVADOR)]


def _som_por_canais(mp, tl, mpi, alvos: list, dur: int, rec: int):
    """Põe cada canal do WAV na sua trilha: troca o mapa de canais do clipe no pool para um canal só, põe, e no fim
    devolve o mapa original (o item na timeline guarda o canal dele; medido no 21.1.2). Liga os itens."""
    orig = mpi.GetAudioMapping() or ""
    try:
        m = json.loads(orig) if orig else {}
    except ValueError:
        m = {}
    n = int(m.get("embedded_audio_channels") or len(alvos))
    volta = orig or json.dumps({"embedded_audio_channels": n, "linked_audio": {}, "track_mapping": {
        str(k + 1): {"channel_idx": [k + 1], "mute": False, "type": "mono"} for k in range(n)}})
    m.setdefault("embedded_audio_channels", n)
    m.setdefault("linked_audio", {})
    itens, erro = [], None
    try:
        for canal, trilha in alvos:
            m["track_mapping"] = {"1": {"channel_idx": [canal], "mute": False, "type": "mono"}}
            if not mpi.SetAudioMapping(json.dumps(m)):
                erro = "o Resolve não aceitou o mapa de canais"
                break
            r = mp.AppendToTimeline([{"mediaPoolItem": mpi, "startFrame": 0, "endFrame": dur, "mediaType": 2,
                                      "trackIndex": trilha, "recordFrame": rec}])
            if not r:
                erro = "o Resolve não pôs na timeline"
                break
            itens += r
    finally:
        mpi.SetAudioMapping(volta)
    if erro and itens:
        tl.DeleteClips(itens)
        itens = []
    if len(itens) > 1:
        tl.SetClipsLinked(itens, True)
    return itens, erro


def _layout_timeline(tl, clipes: list, criar: bool, fps: float) -> dict:
    """Mapa das trilhas: vídeo e estéreo por câmera; o som em trilhas mono por função (MIX L/R, BOOM, LAV 1…n,
    EXTRA 1…n), de qualquer gravador. Timeline montada antes da troca (bloco mono por gravador, "SA BOOM") segue
    como era."""
    cams, sons = [], {}
    for c in clipes:
        if c["tipo"] == "camera" and c["fonte"] not in [x[0] for x in cams]:
            cams.append((c["fonte"], c["curto"]))
        if c["tipo"] == "som":
            n, pistas = sons.get(c["fonte"], (0, []))
            pistas = pistas + [None] * (c["canais"] - len(pistas))
            for k, p in enumerate(c["pistas"]):  # o nome fica se é o mesmo em todo WAV; se muda (lapelas), o número
                pistas[k] = p if pistas[k] in (None, p) else str(k + 1)
            sons[c["fonte"]] = (max(n, c["canais"]), pistas)
    wavs = [c for c in clipes if c["tipo"] == "som"]
    lay = {"video": {}, "cam": {}, "som": {}, "funcao": None, "plano": {}}
    fixos, ocupadas, postos = {}, {}, set()
    st = 0 if criar else tl.GetStartFrame()
    for i in range(1, (0 if criar else tl.GetTrackCount("audio")) + 1):  # o que já está nas trilhas de som
        nome = tl.GetTrackName("audio", i) or ""
        if not RE_FUNCAO.fullmatch(nome):
            continue
        m = re.fullmatch(r"LAV (\d+)", nome)
        for x in tl.GetItemListInTrack("audio", i) or []:
            ocupadas.setdefault(nome, []).append((x.GetStart() - st, x.GetEnd() - st))
            if x.GetMediaPoolItem():
                postos.add(_chave_mp(x.GetMediaPoolItem()))
            if m and " - " in (x.GetName() or ""):  # as pessoas que já estão nas LAV
                fixos.setdefault(_chave_lav(x.GetName().rsplit(" - ", 1)[1]), int(m.group(1)))
    wavs = [c for c in wavs if c["ch"] not in postos]
    lay["plano"] = _desviar_ocupadas(_plano_canais(wavs, fixos), wavs, fps, ocupadas)
    funcoes = sorted({t for x in lay["plano"].values() for _, t in x}, key=_ordem_trilha)
    if criar:
        for _ in funcoes:
            tl.AddTrack("audio", "mono")
        for k, (fid, curto) in enumerate(cams):
            if k:
                tl.AddTrack("video")
            lay["video"][fid] = k + 1
            tl.AddTrack("audio", "stereo")
            lay["cam"][fid] = tl.GetTrackCount("audio")
        tl.DeleteTrack("audio", 1)  # a trilha que a timeline vazia já traz
        lay["funcao"] = {nome: k + 1 for k, nome in enumerate(funcoes)}
        for nome, i in lay["funcao"].items():
            tl.SetTrackName("audio", i, nome)
        for fid, curto in cams:
            lay["cam"][fid] -= 1
            tl.SetTrackName("video", lay["video"][fid], curto)
            tl.SetTrackName("audio", lay["cam"][fid], curto)
        return lay
    na, nv = tl.GetTrackCount("audio"), tl.GetTrackCount("video")
    nomes_a = [tl.GetTrackName("audio", i) for i in range(1, na + 1)]
    tipos_a = [tl.GetTrackSubType("audio", i) for i in range(1, na + 1)]
    nomes_v = [tl.GetTrackName("video", i) for i in range(1, nv + 1)]
    for fid, curto in cams:
        if curto in nomes_v:
            lay["video"][fid] = nomes_v.index(curto) + 1
        for i, (n, t) in enumerate(zip(nomes_a, tipos_a)):
            if n == curto and t == "stereo":
                lay["cam"][fid] = i + 1
    por_funcao = {n: i + 1 for i, n in enumerate(nomes_a) if RE_FUNCAO.fullmatch(n or "") and tipos_a[i] == "mono"}
    if por_funcao:
        lay["funcao"] = por_funcao
    for fid in sons if not por_funcao else []:
        idx = [i + 1 for i, n in enumerate(nomes_a) if n.startswith(f"{fid} ") and tipos_a[i] == "mono"]
        if idx:
            lay["som"][fid] = (idx[0], len(idx))
    if not (lay["video"] or lay["cam"] or lay["som"] or lay["funcao"]):  # timeline montada antes, sem os nomes do Descarga
        estereo = [i + 1 for i, t in enumerate(tipos_a) if t == "stereo"]
        if cams and nv and estereo:
            lay["video"][cams[0][0]], lay["cam"][cams[0][0]] = 1, estereo[0]
        if sons and estereo and estereo[0] > 1 and all(t == "mono" for t in tipos_a[:estereo[0] - 1]):
            lay["som"][next(iter(sons))] = (1, estereo[0] - 1)
    for fid, curto in cams:  # câmera nova nesta timeline: trilhas novas no fim
        if fid not in lay["video"]:
            tl.AddTrack("video")
            lay["video"][fid] = tl.GetTrackCount("video")
            tl.SetTrackName("video", lay["video"][fid], curto)
        if fid not in lay["cam"]:
            tl.AddTrack("audio", "stereo")
            lay["cam"][fid] = tl.GetTrackCount("audio")
            tl.SetTrackName("audio", lay["cam"][fid], curto)
    if lay["funcao"] is None and not lay["som"]:  # timeline sem som nenhum ainda: o som entra por função
        lay["funcao"] = {}
    for nome in funcoes if lay["funcao"] is not None else []:  # função nova nesta timeline: trilha nova no fim
        if nome not in lay["funcao"]:
            tl.AddTrack("audio", "mono")
            lay["funcao"][nome] = tl.GetTrackCount("audio")
            tl.SetTrackName("audio", lay["funcao"][nome], nome)
    for fid, (n, pistas) in sons.items() if lay["funcao"] is None else []:
        if fid not in lay["som"]:
            ini = tl.GetTrackCount("audio") + 1
            for k in range(n):
                tl.AddTrack("audio", "mono")
                tl.SetTrackName("audio", ini + k, f"{fid} {pistas[k] if k < len(pistas) else k + 1}")
            lay["som"][fid] = (ini, n)
    return lay


def _ocupado(itens: list, ini: int, fim: int, fora=None) -> bool:
    return any(a < fim and ini < b for a, b, x in itens if x is not fora)


def montar_resolve(cfg: dict, raiz: Path, diarias: list, rolo: str | None = None, sincronizar: bool = True,
                   projeto_resolve: str | None = None, prefixo: str = "", simular: bool = False,
                   progresso=None, so_brutos: bool = False) -> dict:
    """Leva as diárias (ou um cartão) para o projeto do Resolve: bins, timeline e sync. prefixo ("TESTE ") põe tudo
    numa bin e numa timeline de teste. simular: só mede e compara com a timeline que já existe, sem gravar nada.
    so_brutos: só importa os brutos nas bins; não mede o som nem cria ou toca timeline."""
    if not _TRAVA_RESOLVE.acquire(blocking=False):
        raise Falhou("o Descarga já está mandando material para o Resolve; espere terminar")
    try:
        return _montar_resolve(cfg, raiz, diarias, rolo, sincronizar, projeto_resolve, prefixo, simular,
                               progresso or (lambda *a: None), so_brutos)
    finally:
        _TRAVA_RESOLVE.release()


def _midia_pela_onda(cfg: dict, pasta: Path, diaria: str, progresso, gravar: bool = True) -> tuple:
    """(mídia da diária com cada WAV na equipe da câmera com que casa, o resultado da onda)."""
    onda = {}
    if (pasta / PASTA_REL).is_dir():
        try:
            onda = equipes_pela_onda(cfg, pastas_rel_montadas(cfg, pasta / PASTA_REL, diaria), diaria,
                                     lambda m, k, t: progresso(f"{diaria}: {m}", k, t), refazer=False, gravar=gravar)
        except Falhou as ex:
            onda = {"erro": str(ex)}
    tudo = midia_diaria(pasta, cfg)
    if onda.get("medido") and not onda.get("gravado"):  # não gravou nos relatórios: vale só nesta passada
        for c in tudo:
            x = (onda.get("rolos") or {}).get(c["rolo"])
            if c["tipo"] == "som" and x and not x["manual"] and x["clipes"].get(c["nome"]):
                c["equipes"] = list(x["clipes"][c["nome"]])
                c["equipe"] = c["equipes"][0]
    return tudo, onda


def _montar_resolve(cfg, raiz, diarias, rolo, sincronizar, projeto_resolve, prefixo, simular, progresso, so_brutos=False):
    t_ini = time.time()
    r = conectar_resolve()
    pm = r.GetProjectManager()
    proj = pm.GetCurrentProject()
    if projeto_resolve and (not proj or proj.GetName() != projeto_resolve) and not simular:
        pm.SaveProject()
        proj = pm.LoadProject(projeto_resolve)
        if not proj:
            proj = pm.CreateProject(projeto_resolve)
            if not proj:
                raise Falhou(f"o Resolve não criou o projeto {projeto_resolve}")
            fps = str(((cfg.get("especificacao") or {}).get("video") or {}).get("fps") or "24")
            fps = {"24000/1001": "23.976", "30000/1001": "29.97", "60000/1001": "59.94"}.get(fps, fps.split("/")[0])
            proj.SetSetting("timelineFrameRate", fps)
            proj.SetSetting("timelineResolutionWidth", "1920")
            proj.SetSetting("timelineResolutionHeight", "1080")
    if not proj:
        raise Falhou("não há projeto aberto no Resolve")
    mp = proj.GetMediaPool()
    fps_tl = float(proj.GetSetting("timelineFrameRate") or 24)
    base = round(fps_tl)
    timelines = {proj.GetTimelineByIndex(i + 1).GetName(): proj.GetTimelineByIndex(i + 1)
                 for i in range(proj.GetTimelineCount())}
    saida = {"projeto": proj.GetName(), "diarias": [], "simulado": simular, "so_brutos": so_brutos}
    for nd, diaria in enumerate(diarias):
        pasta = raiz / diaria
        if sincronizar and not so_brutos:
            tudo, onda = _midia_pela_onda(cfg, pasta, diaria, progresso, not simular)
        else:
            tudo, onda = midia_diaria(pasta, cfg), {}
        for c in tudo:
            c["ch"] = _chave_midia(str(c["arq"]))
        alvo = [c for c in tudo if not rolo or c["rolo"] == rolo]
        rel = {"diaria": diaria, "timeline": prefixo + diaria, "importados": 0, "na_timeline": 0, "colocados": {},
               "movidos": 0, "avisos": [], "comparacao": []}
        saida["diarias"].append(rel)
        if onda.get("erro"):
            rel["avisos"].append("não deu para achar a equipe do som pela câmera: " + onda["erro"])
        if onda.get("medido"):
            rel["onda"] = {f"{x['fonte']} ({r})": x["wavs"] for r, x in onda["rolos"].items() if not x["manual"]}
            rel["avisos"] += onda["excecoes"]
        if not alvo:
            rel["avisos"].append("nada de câmera ou som com TC nos relatórios" + (f" do cartão {rolo}" if rolo else ""))
            continue
        pre = f"{diaria} ({nd + 1}/{len(diarias)}): "
        importados_agora = set()
        # 1. bins
        itens_mp, outro_hd = {}, Counter()
        for chave in sorted({tuple(c["bin"]) for c in alvo}):
            caminho = ([prefixo.strip()] if prefixo else []) + [BIN_BRUTO, diaria, *chave]
            pasta_b = _pasta_bin(mp, caminho, criar=not simular)
            ja = {_chave_mp(x): x for x in ((pasta_b.GetClipList() or []) if pasta_b else [])}
            novos = {c["ch"]: str(c["arq"]) for c in alvo if tuple(c["bin"]) == chave and c["ch"] not in ja}
            for c in alvo:
                if c["ch"] in ja and tuple(c["bin"]) == chave:
                    hd = nome_hd(_caminho_mp(ja[c["ch"]]).split("/" + c["ch"].split("/")[0] + "/")[0])
                    if hd != nome_hd(str(raiz.parent)):
                        outro_hd[hd] += 1
            if novos and not simular:
                progresso(pre + f"importando {len(novos)} arquivo(s) em {'/'.join(caminho[-2:])}", None, None)
                mp.SetCurrentFolder(pasta_b)
                mp.ImportMedia(list(novos.values()))
                ja = {_chave_mp(x): x for x in (pasta_b.GetClipList() or [])}
                rel["importados"] += sum(1 for n in novos if n in ja)
                importados_agora.update(n for n in novos if n in ja)
                faltou = [Path(n).name for n in novos if n not in ja]
                if faltou:
                    rel["avisos"].append(f"o Resolve não importou: {', '.join(faltou[:8])}"
                                         + (f" e mais {len(faltou) - 8}" if len(faltou) > 8 else ""))
            itens_mp.update(ja)
        for hd, n in outro_hd.items():
            rel["avisos"].append(f"{n} clipe(s) já estão no projeto pelo {hd}: usei esses, não importei de novo pelo "
                                 f"{nome_hd(str(raiz.parent))}")
        if so_brutos:
            rel["timeline"] = prefixo + diaria
            rel["ja_no_pool"] = sum(1 for c in alvo if c["ch"] in itens_mp) - rel["importados"]
            continue
        for chave in sorted({tuple(c["bin"]) for c in tudo} - {tuple(c["bin"]) for c in alvo}):  # o resto da diária
            pasta_b = _pasta_bin(mp, ([prefixo.strip()] if prefixo else []) + [BIN_BRUTO, diaria, *chave], criar=False)
            itens_mp.update({_chave_mp(x): x for x in ((pasta_b.GetClipList() or []) if pasta_b else [])})
        for c in tudo:  # a régua: onde o Resolve põe o clipe pelo TC que ELE lê (WAV de 23,976 difere do relatório)
            mpi = itens_mp.get(c["ch"])
            tc = (mpi.GetClipProperty("Start TC") if mpi else "") or c["tc"]
            c["mpi"] = mpi
            c["p0"] = _tc_quadros(tc, c["fps"] or base, base)
            c["r"] = fps_tl  # o Resolve toca tudo em tempo real (23,976 na timeline de 24 também: medido)
            if c["tipo"] == "som" and mpi:  # nomes das pistas como o Resolve leu do iXML (o relatório corta a nota)
                md = mpi.GetMetadata() or {}
                c["pistas"] = [md.get(f"Track {k + 1}") or p for k, p in enumerate(c["pistas"])]
        # 2. uma timeline por equipe (só uma, com o nome da diária, quando a diária é de uma equipe só)
        grupos = ordem_equipes(e for c in tudo for e in c["equipes"])
        varias = len(grupos) > 1
        tudo_dia, alvo_dia, rel_dia = tudo, alvo, rel
        antiga = timelines.get(prefixo + diaria) if varias else None
        if antiga is not None:  # a diária era de uma equipe e chegou a outra: a timeline dela ganha o sufixo
            por_arq = {c["ch"]: c["equipe"] for c in tudo_dia}
            eqs_tl = set()
            for tipo in ("video", "audio"):
                for i in range(1, antiga.GetTrackCount(tipo) + 1):
                    for x in antiga.GetItemListInTrack(tipo, i) or []:
                        m = x.GetMediaPoolItem()
                        if m and _chave_mp(m) in por_arq:
                            eqs_tl.add(por_arq[_chave_mp(m)])
            if len(eqs_tl) == 1:
                novo_nome = prefixo + diaria + sufixo_equipe(next(iter(eqs_tl)))
                if novo_nome not in timelines:
                    if simular:
                        timelines[novo_nome] = antiga
                    elif antiga.SetName(novo_nome):
                        timelines[novo_nome] = timelines.pop(prefixo + diaria)
                        rel_dia["avisos"].append(f"a timeline {prefixo + diaria} virou {novo_nome}: a diária agora "
                                                 "tem mais de uma equipe")
            elif len(eqs_tl) > 1:
                rel_dia["avisos"].append(f"a timeline {prefixo + diaria} mistura equipes: ficou como está, e cada "
                                         "equipe ganhou a sua")
        primeiro = True
        for eq in grupos:
            tudo = [c for c in tudo_dia if eq in c["equipes"]]  # o WAV que casa com as duas equipes vai para as duas
            alvo = [c for c in alvo_dia if eq in c["equipes"]]
            if not alvo:
                continue
            if not primeiro:
                rel = {"diaria": diaria, "timeline": "", "importados": 0, "na_timeline": 0, "colocados": {},
                       "movidos": 0, "avisos": [], "comparacao": []}
                saida["diarias"].append(rel)
            primeiro = False
            nome_tl = prefixo + diaria + (sufixo_equipe(eq) if varias else "")
            rel["timeline"], rel["equipe"] = nome_tl, eq
            if varias:  # cada timeline conta só os arquivos da sua equipe
                rel["importados"] = sum(1 for c in alvo if c["ch"] in importados_agora)
            pre = f"{nome_tl} ({nd + 1}/{len(diarias)}): "
            tl = timelines.get(nome_tl)
            if tl is None and simular:
                rel["avisos"].append("ainda não há timeline desta diária: nada a comparar")
                continue
            if tl is None:
                mp.SetCurrentFolder(_pasta_bin(mp, ([prefixo.strip()] if prefixo else []) + [BIN_ASSIST]))
                tl = mp.CreateEmptyTimeline(nome_tl)
                if not tl:
                    raise Falhou(f"o Resolve não criou a timeline {nome_tl}")
                timelines[nome_tl] = tl
                proj.SetCurrentTimeline(tl)
                tl.SetStartTimecode("00:00:00:00")
                lay = _layout_timeline(tl, tudo, criar=True, fps=fps_tl)
            elif not simular:
                proj.SetCurrentTimeline(tl)
                lay = _layout_timeline(tl, tudo, criar=False, fps=fps_tl)
            st = tl.GetStartFrame()
            trilhas = {}
            for tipo in ("video", "audio"):
                for i in range(1, tl.GetTrackCount(tipo) + 1):
                    trilhas[(tipo, i)] = [(x.GetStart(), x.GetEnd(), x) for x in (tl.GetItemListInTrack(tipo, i) or [])]
            tl_itens = {}  # arquivo → (item, trilha)
            for (tipo, i), lst in trilhas.items():
                for a, b, x in lst:
                    p = _chave_mp(x.GetMediaPoolItem()) if x.GetMediaPoolItem() else ""
                    if p and (p not in tl_itens or tipo == "video"):
                        tl_itens[p] = (x, (tipo, i))
            por_nome = {c["nome"]: c for c in tudo}
            desl = lambda c, x: x.GetStart() - st - c["p0"]  # noqa: E731
            for c in tudo:
                c["p"] = (tl_itens[c["ch"]][0].GetStart() - st) if c["ch"] in tl_itens else c["p0"]
            desl_wav = {c["nome"]: c["p"] - c["p0"] for c in tudo if c["tipo"] == "som"}
            # 3. o som que entra agora (no TC) e o vídeo que entra ou que estava parado esperando o som
            wav_novos = [c for c in alvo if c["tipo"] == "som" and c["ch"] not in tl_itens]
            cam_novos = [c for c in alvo if c["tipo"] == "camera" and c["ch"] not in tl_itens]
            rel["na_timeline"] = sum(1 for c in alvo if c["ch"] in tl_itens)
            medidas, plano = {}, {}
            precisa = cam_novos or wav_novos or simular
            if sincronizar and precisa and any(c["tipo"] == "som" for c in tudo):
                medidas, relogios = medir_sync_diaria(tudo, fps_tl, lambda m, k, t: progresso(pre + m, k, t))
                nomes_f = {c["fonte"]: c["curto"] for c in tudo}
                rel["relogios"] = [{"camera": nomes_f.get(f, f), "som": nomes_f.get(r["som"], r["som"]),
                                    "segundos": [round(a[1], 2) for a in r["amostras"]], "achados": r["achados"],
                                    "tentados": r["tentados"]} for f, r in relogios.items()]
                plano = planejar_sync(tudo, medidas, desl_wav)
            if simular:
                for c in tudo:
                    if c["tipo"] == "camera" and c["nome"] in plano and c["ch"] in tl_itens:
                        agora = desl(c, tl_itens[c["ch"]][0])
                        m = medidas.get(c["nome"], {})
                        rel["comparacao"].append({"clipe": c["nome"], "agora": agora, "plano": plano[c["nome"]][0],
                                                  "motivo": plano[c["nome"]][1], "wav": m.get("wav"),
                                                  "quadros": m.get("quadros"), "coef": m.get("coef")})
                continue
            nomes_wav_novos = {c["nome"] for c in wav_novos}
            for c in wav_novos:
                fid = c["fonte"]
                if lay["funcao"] is not None:
                    alvos = [(k, lay["funcao"].get(t)) for k, t in lay["plano"][c["nome"]]]
                    if any(i is None for _, i in alvos):
                        rel["avisos"].append(f"{c['nome']}: falta trilha para algum canal")
                        continue
                else:  # timeline de antes: bloco do gravador
                    if fid not in lay["som"]:
                        rel["avisos"].append(f"{c['nome']}: sem trilhas para o gravador {fid}")
                        continue
                    ini_t, n = lay["som"][fid]
                    if c["canais"] > n:
                        rel["avisos"].append(f"{c['nome']}: {c['canais']} canais e a timeline tem {n} trilhas desse "
                                             "gravador")
                        continue
                    alvos = [(k + 1, ini_t + k) for k in range(c["canais"])]
                mpi = c["mpi"]
                dur = frames_de_tc((mpi.GetClipProperty("Duration") or "") if mpi else "", base) if mpi else None
                if not mpi or not dur:
                    rel["avisos"].append(f"{c['nome']}: não achei no pool")
                    continue
                rec = st + c["p0"]
                faixas = [trilhas.setdefault(("audio", i), []) for _, i in alvos]
                if any(_ocupado(f, rec, rec + dur) for f in faixas):
                    rel["avisos"].append(f"{c['nome']}: o lugar dele na timeline já está ocupado (dois gravadores juntos?)")
                    continue
                progresso(pre + f"colocando o som {c['nome']}", None, None)
                if lay["funcao"] is not None:
                    itens, erro = _som_por_canais(mp, tl, mpi, alvos, dur, rec)
                    if erro:
                        rel["avisos"].append(f"{c['nome']}: {erro}")
                        continue
                    cor = _cor_gravador(cfg, fid)
                    for x in itens:
                        x.SetClipColor(cor)
                else:
                    ok = mp.AppendToTimeline([{"mediaPoolItem": mpi, "startFrame": 0, "endFrame": dur, "mediaType": 2,
                                               "trackIndex": ini_t, "recordFrame": rec}])
                    if not ok:
                        rel["avisos"].append(f"{c['nome']}: o Resolve não pôs na timeline")
                        continue
                for f in faixas:
                    f.append((rec, rec + dur, None))
                rel["colocados"]["som"] = rel["colocados"].get("som", 0) + 1
            for k, c in enumerate(cam_novos):
                fid = c["fonte"]
                d, motivo = plano.get(c["nome"], (0, "sem som" if not sincronizar else "sem som direto"))
                if not sincronizar:
                    d, motivo = 0, "no TC"
                mpi = c["mpi"]
                fr = int(mpi.GetClipProperty("Frames") or 0) if mpi else 0
                if not mpi or not fr:
                    rel["avisos"].append(f"{c['nome']}: não achei no pool")
                    continue
                dur = fr if abs(c["fps"] - fps_tl) < 0.001 else round(fr * fps_tl / max(c["fps"], 1))
                rec = st + c["p0"] + d
                fv = trilhas.setdefault(("video", lay["video"][fid]), [])
                fa = trilhas.setdefault(("audio", lay["cam"][fid]), [])
                if _ocupado(fv, rec, rec + dur) or (c["audio_cam"] and _ocupado(fa, rec, rec + dur)):
                    rel["avisos"].append(f"{c['nome']}: o lugar dele ({motivo}, {d:+d} quadros) já está ocupado")
                    continue
                progresso(pre + f"colocando a câmera {c['nome']}", k + 1, len(cam_novos))
                v = mp.AppendToTimeline([{"mediaPoolItem": mpi, "startFrame": 0, "endFrame": fr, "mediaType": 1,
                                          "trackIndex": lay["video"][fid], "recordFrame": rec}])
                if not v:
                    rel["avisos"].append(f"{c['nome']}: o Resolve não pôs na timeline")
                    continue
                if c["audio_cam"]:
                    a = mp.AppendToTimeline([{"mediaPoolItem": mpi, "startFrame": 0, "endFrame": fr, "mediaType": 2,
                                              "trackIndex": lay["cam"][fid], "recordFrame": rec}])
                    if a:
                        tl.SetClipsLinked([v[0], a[0]], True)
                        fa.append((rec, rec + dur, a[0]))
                fv.append((rec, rec + dur, v[0]))
                rel["colocados"][motivo] = rel["colocados"].get(motivo, 0) + 1
            # vídeo que já estava parado no TC e cujo som chegou agora: sincroniza
            if sincronizar and nomes_wav_novos:
                mover = []
                for p, (x, (tipo, i)) in tl_itens.items():
                    c = por_nome.get(Path(p).name)
                    if tipo != "video" or not c or c["tipo"] != "camera" or c["ch"] != p:
                        continue
                    if (medidas.get(c["nome"]) or {}).get("wav") in nomes_wav_novos and desl(c, x) == 0:
                        novo = plano[c["nome"]][0]
                        if novo:
                            mover.append((x, novo, c))
                neg = sorted([m for m in mover if m[1] < 0], key=lambda m: m[0].GetStart())
                pos = sorted([m for m in mover if m[1] > 0], key=lambda m: -m[0].GetStart())
                for x, novo, c in neg + pos:
                    ini = x.GetStart() + novo
                    fv = trilhas[("video", lay["video"][c["fonte"]])]
                    if _ocupado(fv, ini, ini + x.GetDuration(), fora=x):
                        rel["avisos"].append(f"{c['nome']}: não movi ({novo:+d} quadros), o lugar está ocupado")
                        continue
                    if x.SetPosition({"startFrame": ini}, True):
                        rel["movidos"] += 1
                        fv[:] = [(a, b, y) if y is not x else (ini, ini + x.GetDuration(), x) for a, b, y in fv]
                    else:
                        rel["avisos"].append(f"{c['nome']}: o Resolve não moveu")
            rel["medidos"] = {"confiaveis": sum(1 for m in medidas.values() if m.get("ok")),
                              "total": sum(1 for m in medidas.values() if m.get("wav"))}
    if not simular:
        pm.SaveProject()
    saida["segundos"] = round(time.time() - t_ini, 1)
    return saida


def texto_resolve(R: dict) -> str:
    linhas = [f"Projeto no Resolve: {R['projeto']}" + (" (só comparação, nada gravado)" if R.get("simulado") else "")]
    for d in R["diarias"]:
        if R.get("so_brutos"):
            linhas.append(f"\n{d['timeline']}: {d['importados']} bruto(s) importado(s)"
                          + (f"; {d['ja_no_pool']} já estavam lá" if d.get("ja_no_pool") else "")
                          + ". Nenhuma timeline foi criada ou mexida.")
            linhas += [f"  ⚠️ {a}" for a in d["avisos"]]
            continue
        col = ", ".join(f"{n} {k}" for k, n in d["colocados"].items())
        linhas.append(f"\n{d['timeline']}: {d['importados']} arquivo(s) importado(s), "
                      f"{sum(d['colocados'].values())} posto(s) na timeline" + (f" ({col})" if col else "")
                      + (f", {d['movidos']} vídeo(s) sincronizado(s) com o som que chegou" if d["movidos"] else "")
                      + (f"; {d['na_timeline']} já estavam lá" if d["na_timeline"] else ""))
        for r in d.get("relogios") or []:
            sg = r["segundos"]
            v = lambda x: f"{x:+.1f}".replace(".", ",")  # noqa: E731
            linhas.append(f"  relógio: o som de {r['som']} está {v(sg[0])} s em relação à {r['camera']}"
                          + (f" (vai a {v(sg[-1])} s no fim do dia)" if abs(sg[-1] - sg[0]) >= 0.5 else "")
                          + f", achado em {r['achados']} de {r['tentados']} clipes")
        if d.get("onda"):
            linhas.append("  som de cada gravador, pela câmera com que casa: " + "; ".join(
                f"{r} → " + ", ".join(f"{rot_equipe(e).lower()} {n} WAV" for e, n in x.items())
                for r, x in d["onda"].items()))
        if (d.get("medidos") or {}).get("total"):
            linhas.append(f"  forma de onda: {d['medidos']['confiaveis']} de {d['medidos']['total']} clipes casaram")
        linhas += [f"  ⚠️ {a}" for a in d["avisos"]]
    linhas.append(f"\n{R.get('segundos', 0):g} s")
    return "\n".join(linhas)


# --- o Premiere (XML do Final Cut 7, sem precisar do Premiere aberto) ---

def _pistas_wav(arq: Path, n: int) -> list | None:
    """Nome de cada canal do WAV, na ordem do arquivo, pelo iXML que o gravador escreveu (Zoom, MixPre…). None se não há."""
    try:
        with open(arq, "rb") as f:
            if f.read(12)[8:12] != b"WAVE":
                return None
            fim = arq.stat().st_size
            while f.tell() + 8 <= fim:
                cab = f.read(8)
                tam = int.from_bytes(cab[4:8], "little")
                if cab[:4] == b"iXML":
                    tx = f.read(min(tam, 1 << 20)).decode("utf-8", "replace")
                    nomes = {}
                    for t in re.findall(r"<TRACK>(.*?)</TRACK>", tx, re.S):
                        i = re.search(r"<INTERLEAVE_INDEX>\s*(\d+)", t) or re.search(r"<CHANNEL_INDEX>\s*(\d+)", t)
                        nm = re.search(r"<NAME>(.*?)</NAME>", t, re.S)
                        if i:
                            nomes[int(i.group(1))] = html.unescape(nm.group(1)).strip() if nm else ""
                    return [nomes.get(k + 1) or f"{k + 1}" for k in range(n)] if nomes else None
                if tam == 0xFFFFFFFF:  # RF64: o tamanho de verdade está no ds64; o iXML depois dos dados não é lido
                    return None
                f.seek(tam + (tam & 1), 1)
    except OSError:
        pass
    return None


def _taxa_xml(pai, fps: float):
    r = ET.SubElement(pai, "rate")
    ET.SubElement(r, "timebase").text = str(round(fps))
    ET.SubElement(r, "ntsc").text = "TRUE" if abs(fps - round(fps)) > 0.001 else "FALSE"
    return r


def _faixas_livres(itens: list) -> list:
    """Reparte [(ini, fim, …)] em faixas sem sobreposição: a primeira fica com tudo que cabe."""
    faixas = []
    for it in sorted(itens, key=lambda x: (x[0], x[1])):
        f = next((f for f in faixas if f[-1][1] <= it[0]), None)
        if f is None:
            faixas.append(f := [])
        f.append(it)
    return faixas


def xml_premiere(diaria: str, clipes: list, sequencias: list, fps: float, tamanho: tuple) -> tuple:
    """(texto do XML, {sequência: {"video": [nomes], "audio": [nomes]}}). clipes: midia_diaria. sequencias:
    [(nome, [clipes com ini = quadro na sequência], plano do som)]; vazio = só os bins."""
    sub = lambda p, t, v=None, **a: _com_texto(ET.SubElement(p, t, a), v)  # noqa: E731
    ids = {}  # arquivo → (id do clipe mestre, id do arquivo)
    prontos = set()
    cont = Counter()

    def novo(tipo):
        cont[tipo] += 1
        return f"{tipo}-{cont[tipo]}"

    def taxa_de(c):
        return c["fps"] if c["tipo"] == "camera" else fps

    def quadros(c):
        return max(1, math.floor(c["dur"] * taxa_de(c) + 0.01))

    def arquivo(pai, c):
        fid = ids[c["ch"]][1]
        a = sub(pai, "file", id=fid)
        if fid in prontos:
            return
        prontos.add(fid)
        sub(a, "name", c["nome"])
        sub(a, "pathurl", "file://localhost" + quote(str(c["arq"])))
        _taxa_xml(a, taxa_de(c))
        sub(a, "duration", quadros(c))
        tc = sub(a, "timecode")
        ftc = c["fps"] or fps
        _taxa_xml(tc, ftc)
        sub(tc, "string", c["tc"])
        sub(tc, "frame", _quadro_do_tc(c["tc"], ftc))
        sub(tc, "displayformat", "DF" if ";" in c["tc"] else "NDF")
        sub(sub(tc, "reel"), "name", c["rolo"])
        m = sub(a, "media")
        if c["tipo"] == "camera":
            s = sub(sub(m, "video"), "samplecharacteristics")
            _taxa_xml(s, c["fps"])
            sub(s, "width", c["largura"])
            sub(s, "height", c["altura"])
            sub(s, "pixelaspectratio", "square")
            sub(s, "fielddominance", "none")
        n = c["audio_cam"] if c["tipo"] == "camera" else c["canais"]
        if n:
            au = sub(m, "audio")
            s = sub(au, "samplecharacteristics")
            sub(s, "depth", c.get("bits") or 16)
            sub(s, "samplerate", c.get("taxa") or 48000)
            sub(au, "channelcount", n)

    def mestre(pai, c):
        mid, n = ids[c["ch"]][0], c["audio_cam"] if c["tipo"] == "camera" else c["canais"]
        cl = sub(pai, "clip", id=mid)
        sub(cl, "masterclipid", mid)
        sub(cl, "ismasterclip", "TRUE")
        sub(cl, "name", c["nome"])
        sub(cl, "duration", quadros(c))
        _taxa_xml(cl, taxa_de(c))
        m = sub(cl, "media")
        partes = ([("video", 1)] if c["tipo"] == "camera" else []) + [("audio", k + 1) for k in range(n)]
        nomes = [novo("clipitem") for _ in partes]
        pais = {}
        for (tipo, k), iid in zip(partes, nomes):
            if tipo not in pais:
                pais[tipo] = sub(m, tipo)
            ci = sub(sub(pais[tipo], "track"), "clipitem", id=iid)
            sub(ci, "masterclipid", mid)
            sub(ci, "name", c["nome"])
            _taxa_xml(ci, taxa_de(c))
            arquivo(ci, c)
            if tipo == "audio":
                st = sub(ci, "sourcetrack")
                sub(st, "mediatype", "audio")
                sub(st, "trackindex", k)
            if len(partes) > 1:
                _links(ci, [(i, t, j) for i, (t, j) in zip(nomes, partes)])
        lg = sub(cl, "logginginfo")
        sub(lg, "description", f"{c['curto']} · {c['rolo']}")

    def _links(ci, lista):
        for iid, tipo, trilha, *pos in lista:
            lk = sub(ci, "link")
            sub(lk, "linkclipref", iid)
            sub(lk, "mediatype", tipo)
            sub(lk, "trackindex", trilha)
            sub(lk, "clipindex", pos[0] if pos else 1)

    raiz_x = ET.Element("xmeml", version="4")
    pj = sub(raiz_x, "project")
    sub(pj, "name", diaria)
    topo = sub(pj, "children")

    bins = {}

    def bin_(caminho):
        if not caminho:
            return topo
        if caminho not in bins:
            b = sub(bin_(caminho[:-1]), "bin")
            sub(b, "name", caminho[-1])
            bins[caminho] = sub(b, "children")
        return bins[caminho]

    for c in clipes:
        ids[c["ch"]] = (novo("masterclip"), novo("file"))
        mestre(bin_((BIN_BRUTO, diaria, *c["bin"])), c)

    mapas = {}
    for nome, itens, plano in sequencias:
        # 1. onde cada coisa vai: [(nome da trilha, nome do clipe, itens)]
        trv, tra = [], []
        por_cam = {}
        for c in itens:
            if c["tipo"] == "camera":
                por_cam.setdefault((c["fonte"], c["curto"]), []).append(
                    (c["ini"], c["ini"] + max(1, math.floor(c["dur"] * fps + 0.01)), c))
        por_som = {}
        for c in itens:
            if c["tipo"] == "som":
                for canal, trilha in plano[c["nome"]]:
                    por_som.setdefault(trilha, []).append(
                        (c["ini"], c["ini"] + max(1, math.floor(c["dur"] * fps + 0.01)), c, canal))
        for trilha in sorted(por_som, key=_ordem_trilha):
            tra.append((trilha, "mono", sorted(por_som[trilha], key=lambda x: x[0])))
        for (_, curto), lst in por_cam.items():
            for k, f in enumerate(_faixas_livres(lst)):
                rot = curto + (f" {k + 1}" if k else "")
                trv.append((rot, f))
                com = [x for x in f if x[2]["audio_cam"]]
                if com:
                    tra += [(rot, "stereo", [(*x, lado) for x in com]) for lado in (1, 2)]
        # 2. os ids e os elos de cada arquivo (imagem e canais andam juntos)
        elos, num = {}, {}
        for tipo, trs in (("video", trv), ("audio", tra)):
            for i, tr in enumerate(trs):
                for p, x in enumerate(tr[-1]):
                    if tipo == "audio" and tr[1] == "stereo" and x[3] > x[2]["audio_cam"]:
                        continue
                    num[(tipo, i, p)] = iid = novo("clipitem")
                    elos.setdefault(x[2]["ch"], []).append((iid, tipo, i + 1, p + 1))
        fim = max([x[1] for tr in trv + tra for x in tr[-1]] or [0])
        sq = sub(bin_((BIN_ASSIST,)), "sequence", id=novo("sequence"))
        sub(sq, "name", nome)
        sub(sq, "duration", fim)
        _taxa_xml(sq, fps)
        tc = sub(sq, "timecode")
        _taxa_xml(tc, fps)
        sub(tc, "string", "00:00:00:00")
        sub(tc, "frame", 0)
        sub(tc, "displayformat", "NDF")
        m = sub(sq, "media")
        v = sub(m, "video")
        s = sub(sub(v, "format"), "samplecharacteristics")
        _taxa_xml(s, fps)
        sub(s, "width", tamanho[0])
        sub(s, "height", tamanho[1])
        sub(s, "pixelaspectratio", "square")
        sub(s, "fielddominance", "none")
        a = sub(m, "audio")
        sub(a, "numOutputChannels", 2)
        s = sub(sub(a, "format"), "samplecharacteristics")
        sub(s, "depth", 16)
        sub(s, "samplerate", 48000)
        for tipo, pai, trs in (("video", v, trv), ("audio", a, tra)):
            for i, tr in enumerate(trs):
                at = {}
                if tipo == "audio":
                    est = tr[1] == "stereo"
                    at = {"currentExplodedTrackIndex": str(tr[2][0][3] - 1 if est else 0),
                          "totalExplodedTrackCount": "2" if est else "1",
                          "premiereTrackType": "Stereo" if est else "Mono"}
                t = sub(pai, "track", **at)
                for p, x in enumerate(tr[-1]):
                    iid = num.get((tipo, i, p))
                    if iid is None:
                        continue
                    ini, fim_c, c = x[:3]
                    canal = x[3] if len(x) > 3 else None
                    ci = sub(t, "clipitem", id=iid, **({"premiereChannelType": tr[1]} if tipo == "audio" else {}))
                    sub(ci, "masterclipid", ids[c["ch"]][0])
                    som = tipo == "audio" and c["tipo"] == "som"
                    sub(ci, "name", c["nome"] + (f" - {c['pistas'][canal - 1]}" if som else ""))
                    sub(ci, "enabled", "TRUE")
                    sub(ci, "duration", fim_c - ini)
                    _taxa_xml(ci, fps)
                    sub(ci, "start", ini)
                    sub(ci, "end", fim_c)
                    sub(ci, "in", 0)
                    sub(ci, "out", fim_c - ini)
                    arquivo(ci, c)
                    if canal:
                        st = sub(ci, "sourcetrack")
                        sub(st, "mediatype", "audio")
                        sub(st, "trackindex", canal)
                    if len(elos[c["ch"]]) > 1:
                        _links(ci, elos[c["ch"]])
                sub(t, "enabled", "TRUE")
                sub(t, "locked", "FALSE")
        ta = []
        for rot, tipo_t, _ in tra:
            if not (tipo_t == "stereo" and ta and ta[-1] == rot):
                ta.append(rot)
        mapas[nome] = {"video": [x[0] for x in trv], "audio": ta}
    ET.indent(raiz_x, " ")
    return ('<?xml version="1.0" encoding="UTF-8"?>\n<!DOCTYPE xmeml>\n' + ET.tostring(raiz_x, encoding="unicode") + "\n",
            mapas)


def _com_texto(e, v):
    if v is not None:
        e.text = str(v)
    return e


def _quadro_do_tc(tc: str, fps: float) -> int:
    b = round(fps)
    h, m, s, f = [int(x) for x in re.split(r"[:;.]", tc)]
    n = ((h * 60 + m) * 60 + s) * b + f
    if ";" in tc:  # drop-frame: 2 quadros (4 em 59,94) pulados por minuto, menos nos múltiplos de 10
        mt = h * 60 + m
        n -= round(b / 15) * (mt - mt // 10)
    return n


def premiere_diaria(cfg: dict, pastas_rel: list, diaria: str, rolo: str | None = None, so_brutos: bool = False,
                    sincronizar: bool = True, progresso=None, gravar: bool = True, saida: Path | None = None) -> dict:
    """PREMIERE_<diária>.xml em 00_RELATORIOS de cada HD, apontando para a mídia daquele HD: bins iguais aos do Resolve e,
    se não for so_brutos, uma sequência por equipe com o mesmo sync. saida: grava ali em vez de nos HDs."""
    progresso = progresso or (lambda *a: None)
    pasta = pastas_rel[0].parent
    rel = {"diaria": diaria, "arquivos": [], "avisos": [], "colocados": {}, "mapas": {}, "so_brutos": so_brutos}
    if so_brutos or not sincronizar:
        tudo = midia_diaria(pasta, cfg)
    else:
        tudo, onda = _midia_pela_onda(cfg, pasta, diaria, progresso, gravar)
        if onda.get("erro"):
            rel["avisos"].append("não deu para achar a equipe do som pela câmera: " + onda["erro"])
    alvo = [c for c in tudo if not rolo or c["rolo"] == rolo]
    if not alvo:
        raise Falhou("nada de câmera ou som com TC nos relatórios" + (f" do cartão {rolo}" if rolo else ""))
    esp = fps_num(str((cfg.get("especificacao", {}).get("video") or {}).get("fps") or ""))
    cams = [c for c in alvo if c["tipo"] == "camera"]
    fps = float(esp or (Counter(c["fps"] for c in cams).most_common(1)[0][0] if cams else 24))
    base = round(fps)
    for c in tudo:
        c["ch"] = _chave_midia(str(c["arq"]))
        c["p0"] = c["p"] = _tc_quadros(c["tc"], c["fps"] or base, base)
        c["r"] = fps
        if c["tipo"] == "som":
            c["pistas"] = _pistas_wav(c["arq"], c["canais"]) or c["pistas"]
    sequencias = []
    if not so_brutos:
        grupos = ordem_equipes(e for c in tudo for e in c["equipes"])
        for eq in grupos:
            do_eq = [c for c in tudo if eq in c["equipes"]]
            itens = [c for c in do_eq if c in alvo]
            if not itens:
                continue
            nome = diaria + (sufixo_equipe(eq) if len(grupos) > 1 else "")
            plano = {}
            if sincronizar and any(c["tipo"] == "som" for c in do_eq):
                medidas, _ = medir_sync_diaria(do_eq, fps, lambda m, k, t: progresso(f"{nome}: {m}", k, t))
                plano = planejar_sync(do_eq, medidas, {c["nome"]: 0 for c in do_eq if c["tipo"] == "som"})
            col = Counter()
            novos = []
            for c in itens:
                d, motivo = (0, "som") if c["tipo"] == "som" else plano.get(c["nome"], (0, "no TC"))
                col[motivo] += 1
                novos.append({**c, "ini": max(0, c["p0"] + d)})
            sons = [c for c in novos if c["tipo"] == "som"]
            sequencias.append((nome, novos, _desviar_ocupadas(_plano_canais(sons), sons, fps)))
            rel["colocados"][nome] = dict(col)
    tamanho = Counter((c["largura"], c["altura"]) for c in cams).most_common(1)[0][0] if cams else (1920, 1080)
    rel.update(clipes=len(alvo), fps=fps, tamanho=list(tamanho))
    suf = (f"_{rolo}" if rolo else "") + ("_BRUTOS" if so_brutos else "")
    for pz in [pastas_rel[0]] if saida else pastas_rel:
        # cada HD com o XML que aponta para ele (as cópias são iguais)
        def no_hd(c):
            return {**c, "arq": pz.parent / c["arq"].relative_to(pasta)}
        tx, rel["mapas"] = xml_premiere(diaria, [no_hd(c) for c in alvo],
                                        [(n, [no_hd(c) for c in l], p) for n, l, p in sequencias], fps, tamanho)
        falta = sum(1 for c in alvo if not no_hd(c)["arq"].is_file())
        if falta:
            rel["avisos"].append(f"{falta} arquivo(s) não estão no {nome_hd(str(pz.parent.parent.parent))}")
        dest = (saida or pz) / f"PREMIERE_{diaria}{suf}.xml"
        tmp = dest.with_name("." + dest.name + ".parcial")
        tmp.write_text(tx, encoding="utf-8")
        os.replace(tmp, dest)
        rel["arquivos"].append(str(dest))
    return rel


def texto_premiere(lista: list) -> str:
    linhas = []
    for r in lista:
        linhas.append(f"{r['diaria']}: {r['clipes']} clipe(s) nos bins"
                      + (". Sem sequência." if r["so_brutos"] else ""))
        for nome, col in r["colocados"].items():
            linhas.append(f"  sequência {nome}: " + ", ".join(f"{n} {k}" for k, n in col.items()))
            mp = r["mapas"].get(nome) or {}
            for letra, tipo in (("V", "video"), ("A", "audio")):
                if mp.get(tipo):
                    linhas.append("    " + " · ".join(f"{letra}{i + 1} {n}" for i, n in enumerate(mp[tipo])))
        linhas += [f"  ⚠️ {a}" for a in r["avisos"]]
        linhas += [f"  {a}" for a in r["arquivos"]]
    linhas.append("\nNo Premiere: File › Import, e escolha o XML do HD que está ligado.")
    return "\n".join(linhas)


def verificar(alvo: Path) -> int:
    """Confere de novo uma diária (ou o projeto inteiro) pelos .md5/.xxh64/.sha* de 00_RELATORIOS. Devolve o nº de problemas."""
    alvo = alvo.expanduser()
    diarias = [alvo] if (alvo / PASTA_REL).is_dir() else sorted(d for d in alvo.iterdir() if RE_DIARIA.match(d.name))
    if not diarias:
        raise Falhou(f"não achei diárias (pastas Dnn_AAMMDD com {PASTA_REL}) em {alvo}")
    problemas = 0
    for d in diarias:
        for man in sorted((d / PASTA_REL).glob("*.*")):
            if man.suffix.lstrip(".") not in HASHES:
                continue
            alg = man.suffix.lstrip(".")
            linhas = [ln.rstrip("\n").split("  ", 1) for ln in man.read_text(encoding="utf-8").splitlines() if ln]
            ok = 0
            tirados = {c["arquivo"] for c in ler_json(man.with_suffix(".json"), {}).get("clipes") or [] if c.get("retirado")}
            n = len(linhas)
            linhas = [x for x in linhas if not any(x[1].endswith(f"/{man.stem}/{a}") for a in tirados)] if tirados else linhas
            print(f"{d.name}/{man.name}: {len(linhas)} arquivos" + (f" (fora {n - len(linhas)} retirados de propósito)"
                                                                     if n > len(linhas) else ""), flush=True)
            for h, rel in linhas:
                p = d / rel
                if not p.exists():
                    print(f"  FALTANDO  {rel}")
                    problemas += 1
                    continue
                if hash_arquivo(p, alg) != h:
                    print(f"  DIFERENTE {rel}")
                    problemas += 1
                    continue
                ok += 1
            print(f"  {ok}/{len(linhas)} conferem")
    print("TUDO CONFERE" if problemas == 0 else f"{problemas} PROBLEMA(S)")
    return problemas


# ───────────────────────────── app (navegador) ─────────────────────────────

def _baixar(url: str) -> bytes:
    """Pelo curl do sistema, só https (inclusive nos redirecionamentos): ele usa os certificados do Mac."""
    r = subprocess.run(["curl", "-fsSL", "--proto", "=https", "--proto-redir", "=https", "--connect-timeout", "8",
                        "--max-time", "120", "--max-filesize", "100000000", url], capture_output=True)
    if r.returncode:
        raise Falhou("não consegui falar com o GitHub: " + r.stderr.decode(errors="replace").strip()[-200:])
    return r.stdout


def ler_aviso() -> dict:
    """O canal do aviso no celular. É deste Mac, e não do projeto: quem sabe o canal lê os avisos."""
    a = ler_json(pasta_global() / "aviso.json", {})
    return a if isinstance(a, dict) and re.fullmatch(r"descarga-[a-z0-9]{12}", str(a.get("canal"))) else {}


def ligar_aviso(ligar: bool) -> dict:
    if ligar and not ler_aviso():
        canal = "descarga-" + "".join(secrets.choice("abcdefghjkmnpqrstuvwxyz23456789") for _ in range(12))
        gravar_json(pasta_global() / "aviso.json", {"canal": canal})
    elif not ligar:
        (pasta_global() / "aviso.json").unlink(missing_ok=True)
    return ler_aviso()


def mandar_aviso(canal: str, texto: str, urgente: bool = False, insistir: bool = False) -> None:
    """Pelo ntfy.sh. insistir: a internet do set cai, tenta de novo por 10 minutos."""
    corpo = json.dumps({"topic": canal, "title": "Descarga", "message": texto, "priority": 5 if urgente else 4})
    r = subprocess.run(["curl", "-fsS", "--proto", "=https", "--connect-timeout", "8", "--max-time", "20",
                        *(["--retry", "20", "--retry-all-errors", "--retry-delay", "30", "--retry-max-time", "600"]
                          if insistir else []), "-d", "@-", "https://ntfy.sh"],
                       input=corpo.encode(), capture_output=True)
    if r.returncode:
        raise Falhou("o aviso não saiu: " + r.stderr.decode(errors="replace").strip()[-200:])


def liberado(job: Trabalho) -> bool:
    return job.status == "ok" and bool((job.resultado or {}).get("pode_formatar"))


def texto_aviso(job: Trabalho) -> str:
    """Só cartão, tamanho e resultado: o nome do projeto não sai do Mac."""
    p, pode = job.plano, liberado(job)
    if pode:
        return f"{p['rolo']}: PODE FORMATAR. {humano(p['bytes'])} em {duracao_txt(time.time() - job.t_inicio)}."
    if job.status == "ok":
        return f"{p['rolo']}: conferido, mas com poucas cópias. NÃO FORMATE ainda."
    return f"{p['rolo']}: deu problema. NÃO FORMATE. Veja a mensagem no Mac."


def descarregar_e_avisar(job: Trabalho) -> None:
    executar(job)
    a = ler_aviso()
    if not a or job.status == "cancelado":  # quem cancelou está na frente do Mac
        return
    try:
        mandar_aviso(a["canal"], texto_aviso(job), urgente=not liberado(job), insistir=True)
    except (Falhou, OSError) as e:
        job.evento(str(e))


def _num_versao(v: str) -> tuple:
    m = re.fullmatch(r"v?(\d+(?:\.\d+)*)", v or "")
    return tuple(int(x) for x in m[1].split(".")) if m else ()


def versao_nova() -> dict | None:
    """A última versão publicada no GitHub, se for mais nova que esta."""
    r = json.loads(_baixar(f"https://api.github.com/repos/{REPO}/releases/latest"))
    if _num_versao(r.get("tag_name")) <= _num_versao(VERSAO):
        return None
    zips = [a for a in r.get("assets", []) if a.get("name") == "Descarga.app.zip"]
    return {"versao": r["tag_name"].lstrip("v"), "pagina": f"https://github.com/{REPO}/releases/latest",
            "zip": zips[0]["browser_download_url"] if zips else "", "sha256": (zips[0].get("digest") or "") if zips else ""}


def atualizar_app(nova: dict, app_: Path) -> None:
    """Troca o Descarga.app pela versão nova, conferida antes. O app de agora fica guardado em versao_anterior/."""
    if app_.suffix != ".app" or not os.access(app_.parent, os.W_OK):
        raise Falhou("não consigo trocar o app nesta pasta: mova o Descarga.app para Aplicativos, ou baixe a versão nova na página")
    if not nova["zip"].startswith(f"https://github.com/{REPO}/releases/download/") or not nova["sha256"].startswith("sha256:"):
        raise Falhou("a versão nova não tem um app conferível para baixar: veja a página")
    dados = _baixar(nova["zip"])
    if "sha256:" + hashlib.sha256(dados).hexdigest() != nova["sha256"]:
        raise Falhou("o arquivo baixado não confere com o do GitHub; nada foi trocado")
    guarda = pasta_global() / "versao_anterior" / "Descarga.app"
    try:
        with tempfile.TemporaryDirectory(prefix=".descarga-", dir=app_.parent) as t:
            tmp = Path(t)
            (tmp / "novo.zip").write_bytes(dados)
            novo = tmp / "Descarga.app"
            subprocess.run(["ditto", "-x", "-k", str(tmp / "novo.zip"), t], check=True, capture_output=True)
            subprocess.run(["codesign", "--verify", "--deep", "--strict", str(novo)], check=True, capture_output=True)
            py = (novo / "Contents/Resources/descarga.py").read_text(encoding="utf-8")
            if f'\nVERSAO = "{nova["versao"]}"\n' not in py:
                raise Falhou("o app baixado não é da versão anunciada; nada foi trocado")
            shutil.rmtree(guarda, ignore_errors=True)
            subprocess.run(["ditto", str(app_), str(guarda)], check=True, capture_output=True)
            os.rename(app_, tmp / "velho.app")
            try:
                os.rename(novo, app_)
            except OSError:
                os.rename(tmp / "velho.app", app_)
                raise
    except (OSError, subprocess.CalledProcessError) as e:
        raise Falhou(f"não consegui trocar o app: {e}")


class Estado:
    def __init__(self, cfg: dict):
        self.nova: dict | None = None  # versão mais nova no GitHub
        self.job: Trabalho | None = None
        self.luts = luts_resolve()
        self.fj: dict | None = None  # folha de frames ou burn-in (idem)
        self.cj: dict | None = None  # conferir de novo (idem)
        self.conf: Conferencia | None = None
        self.rj: dict | None = None  # o envio para o Resolve (roda numa thread à parte)
        self.trava = threading.Lock()  # dois pedidos juntos não começam duas cópias
        self.token = secrets.token_urlsafe(16)
        self.usar(cfg)

    def usar(self, cfg: dict) -> None:
        """Passa a trabalhar com outro projeto (ou com o mesmo, salvo de novo)."""
        self.cfg = cfg
        self.prefs_p = Path(cfg["_caminho"]).with_name("descarga_prefs.json")
        self.prefs = ler_json(self.prefs_p, {"destinos": []})
        recentes(cfg["_caminho"])

    def usados(self) -> set:
        raizes = [raiz_destino(self.cfg, d) for d in self.prefs.get("destinos", []) if Path(d).is_dir()]
        return {e.get("fonte") for e in ler_indice(raizes).values() if e.get("fonte")}

    def salvar_prefs(self) -> None:
        try:
            gravar_json(self.prefs_p, self.prefs)
        except OSError:
            pass


def historico(cfg: dict, destinos: list) -> list:
    raizes = [raiz_destino(cfg, d) for d in destinos if Path(d).is_dir()]
    itens = list(ler_indice(raizes).values())
    itens.sort(key=lambda e: e.get("fim", ""), reverse=True)
    return itens


def extras(est: Estado) -> list:
    """Destinos por caminho (uma pasta num RAID, por exemplo) que não são a raiz de um volume."""
    out = []
    for d in est.prefs.get("destinos", []) + est.prefs.get("extras", []):
        if d in [x["caminho"] for x in out] or os.path.dirname(d.rstrip("/")) == "/Volumes":
            continue
        try:
            livre = shutil.disk_usage(d).free
        except OSError:
            livre = None
        out.append({"caminho": d, "nome": d, "tipo": "pasta", "livre": livre, "montado": livre is not None})
    return out


def _fazer_conferencia(cfg: dict, raizes: list, diarias: list, rolo: str, conf: Conferencia, prog) -> dict:
    try:
        return {"cartoes": conferir_de_novo(cfg, raizes, diarias, rolo, conf)}
    except Cancelado:
        raise Falhou("conferência cancelada. O que já tinha terminado ficou registrado")


def _em_fundo(j: dict, fazer) -> None:
    """Roda fazer(prog) numa thread à parte; a tela acompanha j pelo /api/estado."""
    def prog(msg, k=None, t=None):
        j.update(msg=msg, k=k, t=t)

    def rodar():
        try:
            j.update(**fazer(prog), fase="fim")
        except Falhou as e:
            j.update(erro=str(e), fase="fim")
        except Exception as e:  # noqa: BLE001
            traceback.print_exc()
            j.update(erro=f"erro inesperado: {e}", fase="fim")
    threading.Thread(target=rodar, daemon=True).start()


def _fazer_frames(cfg: dict, tipo: str, pastas: list, diaria: str, raw: bool, prog) -> dict:
    R = (frames_burnin if tipo == "burnin" else folha_diaria)(cfg, pastas, diaria, raw=raw, progresso=prog)
    R["raw_sem_imagem"] = len(raw_pendentes(cfg, pastas, diaria))
    R["hds"] = [nome_hd(str(pz.parent.parent)) for pz in pastas]
    return {"resultado": R}


def _fazer_resolve(cfg: dict, raiz: Path, dias: list, rolo, sinc: bool, proj, so_brutos: bool, prog) -> dict:
    R = montar_resolve(cfg, raiz, dias, rolo, sinc, proj, progresso=prog, so_brutos=so_brutos)
    return {"resultado": R, "texto": texto_resolve(R)}


def _fazer_premiere(cfg: dict, pastas: dict, rolo, so_brutos: bool, sinc: bool, prog) -> dict:
    """pastas: {diária: [00_RELATORIOS de cada HD marcado]}."""
    R = [premiere_diaria(cfg, pz, d, rolo, so_brutos, sinc, prog) for d, pz in pastas.items()]
    return {"texto": texto_premiere(R), "arquivos": [a for r in R for a in r["arquivos"]]}


def fazer_handler(est: Estado):
    class H(BaseHTTPRequestHandler):
        def log_message(self, *a):  # silêncio no Terminal
            pass

        def _resp(self, cod: int, corpo, tipo="application/json; charset=utf-8"):
            dados = corpo if isinstance(corpo, bytes) else (
                json.dumps(corpo, ensure_ascii=False).encode() if tipo.startswith("application/json")
                else corpo.encode())
            self.send_response(cod)
            self.send_header("Content-Type", tipo)
            self.send_header("Content-Length", str(len(dados)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(dados)

        def _token_ok(self, q) -> bool:
            return (q.get("t", [""])[0] == est.token) or self.headers.get("X-Token") == est.token

        def do_GET(self):
            u = urlparse(self.path)
            q = parse_qs(u.query)
            if not self._token_ok(q):
                return self._resp(403, "abra pelo link que o Terminal mostrou", "text/plain; charset=utf-8")
            if u.path == "/":
                return self._resp(200, PAGINA.replace("__TOKEN__", est.token), "text/html; charset=utf-8")
            if u.path == "/api/estado":
                cfg = est.cfg
                return self._resp(200, {
                    "projeto": {k: v for k, v in cfg.items() if not k.startswith("_")},
                    "volumes": volumes(cfg), "prefs": est.prefs, "extras": extras(est), "ffprobe": bool(achar_ffprobe()),
                    "job": est.job.para_json() if est.job else None, "versao": VERSAO, "xxh64": xxh64_ok(),
                    "projeto_caminho": cfg["_caminho"], "recentes": recentes(), "usados": sorted(est.usados()),
                    "luts": sorted(x.name for x in Path(cfg["_caminho"]).parent.glob("*.cube")), "luts_resolve": est.luts,
                    "historico": historico(cfg, est.prefs.get("destinos", [])), "hoje": hoje_da_diaria(cfg).isoformat(),
                    "diarias": sorted(diarias_existentes([raiz_destino(cfg, d) for d in est.prefs.get("destinos", [])
                                                          if Path(d).is_dir()]), reverse=True),
                    "chrome": bool(achar_chrome()), "resolve_job": est.rj, "frames_job": est.fj,
                    "conf_job": est.cj and {**est.cj, "k": est.conf.feito, "t": est.conf.total, "msg": est.conf.msg},
                    "aviso": ler_aviso(), "nova": est.nova and {k: est.nova[k] for k in ("versao", "pagina")}})
            return self._resp(404, {"erro": "não existe"})

        def do_POST(self):
            u = urlparse(self.path)
            if not self._token_ok(parse_qs(u.query)):
                return self._resp(403, {"erro": "token"})
            try:
                n = int(self.headers.get("Content-Length") or 0)
                b = json.loads(self.rfile.read(n) or b"{}")
            except ValueError:
                return self._resp(400, {"erro": "json inválido"})
            try:
                return self._resp(200, self._post(u.path, b))
            except Falhou as e:
                return self._resp(200, {"erro": str(e)})
            except Exception as e:  # noqa: BLE001
                traceback.print_exc()
                return self._resp(200, {"erro": f"erro inesperado: {e}"})

        def _post(self, caminho: str, b: dict) -> dict:
            cfg = est.cfg
            ocupado = est.job is not None and est.job.fase != "fim"
            conferindo = est.cj is not None and est.cj["fase"] != "fim"
            if conferindo and caminho in ("/api/iniciar", "/api/renumerar", "/api/mudar_diaria", "/api/retirar", "/api/salvar_projeto",
                                          "/api/abrir_projeto", "/api/novo_projeto", "/api/refazer", "/api/equipe_rolo",
                                          "/api/equipes_onda", "/api/pdf_frames", "/api/burnin", "/api/resolve_montar", "/api/atualizar"):
                raise Falhou("estou conferindo os HDs de novo: espere terminar ou cancele a conferência")
            if caminho in ("/api/planejar", "/api/iniciar"):
                data = dt.date.fromisoformat(b["data"]) if b.get("data") else None
                plano = planejar(cfg, b.get("origem", ""), b.get("fonte", ""), b.get("destinos", []), data,
                                 int(b["n_diaria"]) if b.get("n_diaria") else None, b.get("rolo") or None,
                                 b.get("equipe"))
                if caminho == "/api/planejar":
                    plano = dict(plano, arquivos=len(plano["arquivos"]))
                    plano["livre"] = {d: shutil.disk_usage(d).free for d in b.get("destinos", [])}
                    return {"plano": plano}
                if ocupado:
                    raise Falhou("já tem uma descarga rodando")
                if plano["ja_descarregado"] and not b.get("confirmar_repetido"):
                    raise Falhou("este cartão já foi descarregado; confirme antes")
                if falta := [x for x in plano["confirmar"] if x not in (b.get("confirmado") or [])]:
                    raise Falhou("isto não bate, e precisa da sua confirmação: " + " ".join(falta))
                with est.trava:  # ler o cartão demora: confere de novo na hora de começar
                    if est.job is not None and est.job.fase != "fim":
                        raise Falhou("já tem uma descarga rodando")
                    est.job = Trabalho(cfg, plano)
                threading.Thread(target=descarregar_e_avisar, args=(est.job,), daemon=True).start()
                est.prefs["destinos"] = b.get("destinos", [])
                vol = Path(plano["origem"])
                if vol.parent == Path("/Volumes"):  # lembra a fonte de cada cartão (dois gravadores de som, p. ex.)
                    est.prefs.setdefault("fonte_por_cartao", {})[vol.name] = plano["fonte"]["id"]
                est.salvar_prefs()
                return {"ok": True}
            if caminho in ("/api/salvar_projeto", "/api/abrir_projeto", "/api/novo_projeto") and ocupado:
                raise Falhou("espere a descarga terminar para mexer no projeto")
            if caminho == "/api/nova_fonte":  # vale durante a cópia: o trabalho que está rodando tem o projeto dele
                f = b.get("fonte") or {}
                est.usar(acrescentar(cfg, {k: f.get(k) for k in ("nome", "tipo", "rolo", "pasta", "curva", "equipe")}))
                return {"ok": True, "id": est.cfg["fontes"][-1]["id"]}
            if caminho == "/api/nova_equipe":
                q = equipe_limpa(b.get("equipe"))
                if not q:
                    raise Falhou("escreva o nome ou o número da equipe")
                est.usar(acrescentar(cfg, equipe=q))
                return {"ok": True, "equipe": q}
            if caminho == "/api/aviso":
                if b.get("testar"):
                    if not ler_aviso():
                        raise Falhou("ligue o aviso primeiro")
                    mandar_aviso(ler_aviso()["canal"], "Teste: o aviso do Descarga está funcionando.")
                    return {"ok": True}
                return {"ok": True, "aviso": ligar_aviso(bool(b.get("ligar")))}
            if caminho == "/api/salvar_projeto":
                p = Path(cfg["_caminho"])
                dados = validar_projeto(b.get("projeto") or {}, cfg, est.usados(), bool(b.get("forcar")))
                trazer_luts(dados, p.parent)
                salvar_projeto(p, dados)
                est.usar(carregar_projeto(p))
                return {"ok": True}
            if caminho in ("/api/abrir_projeto", "/api/novo_projeto"):
                p = Path(str(b.get("caminho") or "")).expanduser()
                if not str(p) or str(p) == ".":
                    raise Falhou("escolha uma pasta ou um projeto.json")
                if p.suffix.lower() != ".json":
                    p = p / "projeto.json"
                if caminho == "/api/novo_projeto":
                    if p.exists():
                        raise Falhou(f"já existe um projeto em {p.parent}: use Abrir projeto")
                    p.parent.mkdir(parents=True, exist_ok=True)
                    gravar_json(p, projeto_modelo(b.get("nome") or p.parent.name))
                elif not p.is_file():
                    raise Falhou(f"não achei o projeto {p}")
                est.usar(carregar_projeto(p))
                return {"ok": True, "caminho": str(p)}
            if caminho == "/api/extra":
                d = str(Path(b.get("caminho", "")).expanduser())
                if not Path(d).is_dir():
                    raise Falhou(f"a pasta {d} não existe")
                est.prefs.setdefault("extras", [])
                if d not in est.prefs["extras"]:
                    est.prefs["extras"].append(d)
                est.salvar_prefs()
                return {"ok": True}
            if caminho == "/api/cancelar_conferencia":
                if est.conf:
                    est.conf.cancelar = True
                return {"ok": True}
            if caminho in ("/api/renumerar", "/api/mudar_diaria", "/api/retirar", "/api/arquivos", "/api/conferir"):
                if caminho != "/api/arquivos" and (ocupado or any(x and x.get("fase") != "fim" for x in (est.rj, est.fj))):
                    raise Falhou("espere a descarga, os frames ou a montagem no Resolve terminar para mexer nos cartões")
                raizes = [raiz_destino(cfg, d) for d in est.prefs.get("destinos", []) if Path(d).is_dir()]
                diaria, rolo = str(b.get("diaria") or ""), str(b.get("rolo") or "")
                if caminho == "/api/mudar_diaria":
                    rolos = [rolo]
                    if b.get("todos"):
                        rolos = [k for k, e in ler_indice(raizes).items()
                                 if e.get("diaria") == diaria and e.get("status") != "cancelado"]
                    return {"ok": True, **mudar_diaria(cfg, raizes, rolos, str(b.get("para") or ""), bool(b.get("simular")))}
                if caminho == "/api/arquivos":
                    return {"ok": True, "arquivos": arquivos_do_cartao(cfg, raizes, diaria, rolo)}
                if caminho == "/api/retirar":
                    return {"ok": True, "n": marcar_retirados(cfg, raizes, diaria, rolo, list(b.get("arquivos") or []),
                                                              str(b.get("motivo") or ""))}
                if caminho == "/api/conferir":
                    if conferindo:
                        raise Falhou("já estou conferindo")
                    est.conf = Conferencia()
                    est.cj = {"fase": "rodando", "inicio": time.time()}
                    _em_fundo(est.cj, functools.partial(_fazer_conferencia, cfg, raizes,
                                                        [diaria] if diaria else sorted(diarias_existentes(raizes)), rolo, est.conf))
                    return {"ok": True}
                return {"ok": True, **renumerar(cfg, raizes, {str(b.get("rolo") or ""): str(b.get("novo") or "")},
                                                bool(b.get("simular")))}
            if caminho == "/api/refazer":
                raizes = [raiz_destino(cfg, d) for d in est.prefs.get("destinos", [])]
                return {"ok": True, **refazer_relatorios(cfg, [r for r in raizes if r.is_dir()])}
            if caminho in ("/api/diaria", "/api/salvar_diaria", "/api/pdf_diaria", "/api/equipe_rolo",
                           "/api/equipes_onda"):
                diaria = str(b.get("diaria") or "")
                pastas = pastas_da_diaria(cfg, est.prefs.get("destinos", []), diaria)
                onda = None
                if caminho == "/api/equipe_rolo":
                    trocar_equipe_rolo(cfg, pastas, diaria, str(b.get("rolo") or ""),
                                       None if b.get("auto") else str(b.get("equipe") or ""))
                if caminho == "/api/equipes_onda":
                    if ocupado:
                        raise Falhou("espere a descarga terminar (a medição do som disputa o disco)")
                    onda = equipes_pela_onda(cfg, pastas, diaria)
                if caminho == "/api/salvar_diaria":
                    salvar_info_diaria(pastas, b)
                    for pz in pastas:
                        gerar_relatorio_diaria(pz, diaria, cfg)
                if caminho == "/api/pdf_diaria" and ocupado:
                    raise Falhou("espere a descarga terminar para gerar o PDF (o Chrome disputa o disco)")
                r = resumo_diaria(cfg, pastas, diaria, pdf=caminho == "/api/pdf_diaria")
                r["pdfs_existentes"] = [str(pz / f"RESUMO_{diaria}.pdf") for pz in pastas
                                        if (pz / f"RESUMO_{diaria}.pdf").exists()]
                if onda is not None:
                    r["onda"] = onda
                return {"ok": True, **r}
            if caminho in ("/api/pdf_frames", "/api/burnin"):
                burnin = caminho == "/api/burnin"
                if ocupado:
                    raise Falhou("espere a descarga terminar para " + ("tirar os frames (o ffmpeg disputa o disco)"
                                 if burnin else "gerar o PDF (o Chrome disputa o disco)"))
                if est.fj and est.fj["fase"] != "fim":
                    raise Falhou("o Descarga já está gerando frames; espere terminar")
                diaria = str(b.get("diaria") or "")
                pastas = pastas_da_diaria(cfg, est.prefs.get("destinos", []), diaria)
                if "raw" not in b and (n := len(raw_pendentes(cfg, pastas, diaria))):
                    return {"ok": True, "raw_pendentes": n}
                est.fj = {"fase": "rodando", "tipo": "burnin" if burnin else "folha", "diaria": diaria,
                          "msg": "Lendo a diária", "k": None, "t": None, "inicio": time.time()}
                _em_fundo(est.fj, functools.partial(_fazer_frames, cfg, est.fj["tipo"], pastas, diaria,
                                                    bool(b.get("raw", True))))
                return {"ok": True, "iniciado": est.fj["inicio"]}
            if caminho == "/api/resolve_info":
                diaria = str(b.get("diaria") or "")
                rolos = []
                if RE_DIARIA.match(diaria):
                    try:
                        rolos = [r["entrada"]["rolo"] for r in rolos_da_pasta(
                            pastas_da_diaria(cfg, est.prefs.get("destinos", []), diaria)[0])
                            if _tipo_rolo(r, cfg) in ("camera", "som")]
                    except Falhou:
                        pass
                return {"ok": True, **resolve_info(), "rolos": rolos}
            if caminho == "/api/resolve_montar":
                if ocupado:
                    raise Falhou("espere a descarga terminar (a medição do som disputa o disco)")
                if est.rj and est.rj.get("fase") != "fim":
                    raise Falhou("o Descarga já está mandando material para a edição")
                escopo, diaria = b.get("escopo"), str(b.get("diaria") or "")
                if escopo == "projeto":
                    raizes = [raiz_destino(cfg, x) for x in est.prefs.get("destinos", [])]
                    raizes = [x for x in raizes if x.is_dir()]
                    if not raizes:
                        raise Falhou("nenhum destino marcado tem a pasta do projeto")
                    raiz, dias, rolo = raizes[0], sorted(diarias_existentes(raizes[:1])), None
                elif escopo in ("diaria", "cartao"):
                    raiz = pastas_da_diaria(cfg, est.prefs.get("destinos", []), diaria)[0].parent.parent
                    dias, rolo = [diaria], (str(b.get("rolo") or "") or None) if escopo == "cartao" else None
                    if escopo == "cartao" and not rolo:
                        raise Falhou("escolha o cartão")
                else:
                    raise Falhou("escolha o que incluir")
                so_brutos, sinc = b.get("etapa") == "brutos", bool(b.get("sincronizar", True))
                if b.get("programa") == "premiere":
                    pastas = {d: pastas_da_diaria(cfg, est.prefs.get("destinos", []), d) for d in dias}
                    est.rj = {"fase": "rodando", "programa": "premiere", "msg": "lendo a diária", "k": None, "t": None,
                              "inicio": agora()}
                    _em_fundo(est.rj, functools.partial(_fazer_premiere, cfg, pastas, rolo, so_brutos, sinc))
                    return {"ok": True}
                est.rj = {"fase": "rodando", "msg": "conectando ao Resolve…", "k": None, "t": None,
                          "hd": nome_hd(str(raiz.parent)), "inicio": agora()}
                _em_fundo(est.rj, functools.partial(_fazer_resolve, cfg, raiz, dias, rolo, sinc,
                                                    str(b.get("projeto_resolve") or "").strip() or None, so_brutos))
                return {"ok": True}
            if caminho == "/api/cancelar":
                if est.job:
                    est.job.cancelar = True
                return {"ok": True}
            if caminho == "/api/atualizar":
                if ocupado or any(x and x.get("fase") != "fim" for x in (est.rj, est.fj)):
                    raise Falhou("espere o trabalho que está rodando terminar para atualizar")
                if not est.nova:
                    raise Falhou("o app já está na última versão")
                atualizar_app(est.nova, Path(__file__).resolve().parents[2])
                est.nova = None
                return {"ok": True}
            if caminho == "/api/limpar":
                if not ocupado:
                    est.job = None
                return {"ok": True}
            if caminho == "/api/ejetar":
                j = est.job
                if not j or j.fase != "fim" or not (j.resultado or {}).get("pode_formatar"):
                    raise Falhou("só ejeto o cartão depois de uma descarga conferida")
                vol = Path(j.plano["origem"])
                while vol.parent != Path("/Volumes") and vol != vol.parent:
                    vol = vol.parent
                if vol.parent != Path("/Volumes"):
                    raise Falhou("a origem não é um volume em /Volumes")
                r = subprocess.run(["diskutil", "eject", str(vol)], capture_output=True, text=True)
                if r.returncode:
                    raise Falhou(r.stderr.strip() or r.stdout.strip())
                return {"ok": True, "msg": r.stdout.strip()}
            if caminho == "/api/abrir":
                alvo = Path(b.get("caminho", ""))
                raizes = [raiz_destino(cfg, d) for d in est.prefs.get("destinos", [])]
                if not any(alvo.resolve().is_relative_to(r.resolve()) for r in raizes if r.exists()) or not alvo.exists():
                    raise Falhou("só abro arquivos e pastas dos destinos do projeto")
                subprocess.run(["open", "-R", str(alvo)] if b.get("revelar") else ["open", str(alvo)])
                return {"ok": True}
            raise Falhou("não existe")
    return H


def app(cfg: dict, porta: int, abrir: bool = True) -> None:
    est = Estado(cfg)
    srv = None
    for p in range(porta, porta + 20):
        try:
            srv = ThreadingHTTPServer(("127.0.0.1", p), fazer_handler(est))
            break
        except OSError:
            continue
    if not srv:
        raise Falhou("não achei porta livre")
    url = f"http://127.0.0.1:{srv.server_address[1]}/?t={est.token}"
    if MAC:
        try:  # não deixa o Mac dormir enquanto o app estiver aberto
            subprocess.Popen(["caffeinate", "-ims", "-w", str(os.getpid())])
        except OSError:
            pass
    print(f"\n  DESCARGA · {cfg['projeto']}\n  aberto em {url}\n"
          f"  Deixe esta janela aberta enquanto descarrega (fechar aqui interrompe a cópia).\n", flush=True)
    if abrir:
        webbrowser.open(url)

    def procurar_versao() -> None:
        try:
            est.nova = versao_nova()
        except Exception:  # noqa: BLE001  (sem internet no set é o normal: segue calado)
            pass
    threading.Thread(target=procurar_versao, daemon=True).start()

    def encerrar() -> None:
        if est.job and est.job.fase != "fim":
            est.job.cancelar = True
            limite = time.time() + 8  # dá tempo de apagar os .descarga-parcial
            while est.job.fase != "fim" and time.time() < limite:
                time.sleep(0.2)

    pai = os.environ.get("DESCARGA_PAI")
    if pai:  # aberto pelo Descarga.app: se o app sumir (forçar sair), cancela e fecha
        def vigiar() -> None:
            while os.getppid() == int(pai):
                time.sleep(1)
            encerrar()
            os._exit(0)
        threading.Thread(target=vigiar, daemon=True).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        encerrar()
        print("\nfechado.")


# ───────────────────────────── linha de comando ─────────────────────────────

def cli_copiar(cfg: dict, a) -> int:
    data = dt.date.fromisoformat(a.data) if a.data else None
    plano = planejar(cfg, a.origem, a.fonte, a.destinos, data, a.diaria, a.rolo, a.equipe)
    print(f"{plano['rolo']} → {plano['diaria']} · {len(plano['arquivos'])} arquivos · {humano(plano['bytes'])}")
    for d in plano["destinos"]:
        print(f"  destino: {d}")
    for av in plano.get("avisos", []):
        print("  ATENÇÃO: " + av)
    if plano["ja_descarregado"] and not a.sim:
        for e in plano["ja_descarregado"]:
            print(f"  ATENÇÃO: este cartão já foi descarregado como {e['rolo']} ({e['diaria']}, {e['status']}).")
        print("  Use --rolo para retomar no mesmo rolo, ou --sim para copiar de novo como rolo novo.")
        return 2
    if plano["confirmar"] and not a.confirmar:
        print("  Não copiei. Isto não bate:\n" + "\n".join(f"  - {x}" for x in plano["confirmar"])
              + "\n  Acerte --fonte, --data ou --diaria, ou use --confirmar se está certo assim.")
        return 2
    job = Trabalho(cfg, plano)
    t = threading.Thread(target=executar, args=(job,), daemon=True)
    t.start()
    try:
        while t.is_alive():
            t.join(1)
            s = job.para_json()
            if s["total"]:
                pct = 100 * s["feito"] / s["total"]
                print(f"\r  {s['fase']:<12} {pct:5.1f}%  {humano(s['velocidade'])}/s  {s['arquivo'][-50:]:<50}",
                      end="", flush=True)
    except KeyboardInterrupt:
        job.cancelar = True
        t.join()
    print(f"\n{job.status.upper()}: {job.msg}")
    if job.resultado:
        print(f"relatório: {job.resultado['relatorio']}")
    return 0 if job.status == "ok" else 1


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="descarga", description="Descarga de cartões com conferência por hash.")
    sub = ap.add_subparsers(dest="cmd")
    proj, hds, dia = (argparse.ArgumentParser(add_help=False) for _ in range(3))  # opções de mais de um comando
    proj.add_argument("--projeto", default=str(Path(__file__).with_name("projeto.json")))
    hds.add_argument("pasta", nargs="+", help="os HDs (ou as pastas do projeto neles)")
    dia.add_argument("--diaria", required=True, help="ex.: D01_261208")
    pa = sub.add_parser("app", parents=[proj], help="abre o app no navegador")
    pa.add_argument("--porta", type=int, default=8765)
    pa.add_argument("--sem-navegador", action="store_true")
    pa.add_argument("--criar", action="store_true", help="se o projeto.json não existir, cria um modelo")
    pc = sub.add_parser("copiar", parents=[proj], help="descarrega um cartão pela linha de comando")
    pc.add_argument("--origem", required=True)
    pc.add_argument("--fonte", required=True, help="id da fonte no projeto (A, B, SD...)")
    pc.add_argument("--destinos", nargs="+", required=True)
    pc.add_argument("--data", help="data da diária AAAA-MM-DD (padrão: a dos clipes)")
    pc.add_argument("--diaria", type=int, help="número da diária (padrão: a que já tem essa data, ou a próxima)")
    pc.add_argument("--confirmar", action="store_true", help="copia mesmo se a câmera, a letra ou a data não baterem com o escolhido")
    pc.add_argument("--rolo", help="nome do rolo (padrão: o próximo da fonte)")
    pc.add_argument("--sim", action="store_true", help="copia mesmo se o cartão já foi descarregado")
    pc.add_argument("--equipe", help="equipe do cartão (padrão: a da fonte no projeto)")
    pv = sub.add_parser("verificar", help="confere de novo uma diária ou o projeto pelos arquivos de hash")
    pv.add_argument("pasta")
    ps = sub.add_parser("resumo", parents=[proj, hds, dia], help="resumo da diária para a equipe (HTML, PDF e texto para o WhatsApp)")
    ps.add_argument("--pdf", action="store_true", help="gera também o PDF (precisa do Google Chrome)")
    for k in CAMPOS_DIARIA:
        ps.add_argument(f"--{k}", help=f"grava {k} da diária antes de gerar")
    pf = sub.add_parser("frames", parents=[proj, hds, dia], help="folha de frames da diária em PDF (um frame por clipe, para a equipe)")
    pf.add_argument("--sem-pdf", action="store_true", help="só o HTML")
    pf.add_argument("--sem-raw", action="store_true", help="não usa o Resolve para os clipes RAW")
    pb = sub.add_parser("burnin", parents=[proj, hds, dia], help="frames da diária em JPG (1920 px) com nome do clipe, TC, câmera e data na imagem")
    pb.add_argument("--largura", type=int, default=BURNIN_LARGURA, help=f"largura em px (padrão {BURNIN_LARGURA})")
    pb.add_argument("--opacidade", type=float, default=BURNIN_OPACIDADE,
                    help=f"opacidade do texto, 0 a 1 (padrão {BURNIN_OPACIDADE})")
    pb.add_argument("--sem-raw", action="store_true", help="não usa o Resolve para os clipes RAW")
    pz = sub.add_parser("resolve", parents=[proj], help="leva o material para o projeto aberto no DaVinci Resolve Studio: bins, timeline "
                                         "por diária e sync pela forma de onda")
    pz.add_argument("pasta", help="o HD (ou a pasta do projeto nele) de onde a mídia vai ser ligada")
    pz.add_argument("--diaria", help="só esta diária (ex.: D03_261209); sem ela, todas")
    pz.add_argument("--rolo", help="só este cartão da diária (ex.: A005)")
    pz.add_argument("--so-brutos", action="store_true", help="só importa os brutos nas bins, sem timeline")
    pz.add_argument("--premiere", action="store_true", help="em vez do Resolve, gera o XML para o Premiere em 00_RELATORIOS")
    pz.add_argument("--saida", help="com --premiere: pasta onde gravar o XML, em vez dos HDs")
    pz.add_argument("--sem-sync", action="store_true", help="tudo no TC, sem medir a forma de onda")
    pz.add_argument("--projeto-resolve", help="abre (ou cria) este projeto no Resolve antes")
    pz.add_argument("--simular", action="store_true", help="só mede e compara com a timeline que já existe")
    pz.add_argument("--teste", action="store_true", help=argparse.SUPPRESS)
    pz.add_argument("--json", help=argparse.SUPPRESS)
    px = sub.add_parser("compilar-xxh64", help=argparse.SUPPRESS)
    px.add_argument("saida")
    pr = sub.add_parser("relatorio", parents=[proj, hds], help="leva o LOG_*.csv mais novo para todos os HDs e refaz os relatórios")
    pn = sub.add_parser("renumerar", parents=[proj], help="troca o número de cartões já descarregados em todos os HDs (pasta, índice e "
                                          "relatórios). Sem --sim, só mostra o que faria")
    pn.add_argument("pasta", nargs="+", help="os HDs (ou as pastas do projeto neles), todos os que têm o cartão")
    pn.add_argument("--trocar", nargs="+", required=True, metavar="VELHO=NOVO", help="ex.: A010=A009 A011=A010")
    pn.add_argument("--sim", action="store_true", help="faz de verdade")
    a = ap.parse_args(argv)
    try:
        if a.cmd == "copiar":
            return cli_copiar(carregar_projeto(Path(a.projeto)), a)
        if a.cmd == "resumo":
            cfg = carregar_projeto(Path(a.projeto))
            pastas = pastas_da_diaria(cfg, a.pasta, a.diaria)
            novos = {k: getattr(a, k) for k in CAMPOS_DIARIA if getattr(a, k) is not None}
            if novos:
                salvar_info_diaria(pastas, {**ler_info_diaria(pastas), **novos})
                for pz in pastas:
                    gerar_relatorio_diaria(pz, a.diaria, cfg)
            r = resumo_diaria(cfg, pastas, a.diaria, pdf=a.pdf)
            print(r["texto"] + "\n\n" + "\n".join(r["pdf"] or [r["html"]]))
            return 0
        if a.cmd == "frames":
            cfg = carregar_projeto(Path(a.projeto))
            r = folha_diaria(cfg, pastas_da_diaria(cfg, a.pasta, a.diaria), a.diaria, pdf=not a.sem_pdf,
                             raw=not a.sem_raw)
            print(f"{r['clipes']} clipes\n" + "\n".join((r["pdf"] or [r["html"]]) + r["avisos"]))
            return 0
        if a.cmd == "burnin":
            cfg = carregar_projeto(Path(a.projeto))
            r = frames_burnin(cfg, pastas_da_diaria(cfg, a.pasta, a.diaria), a.diaria, a.largura,
                              max(0.1, min(a.opacidade, 1.0)), raw=not a.sem_raw)
            print(f"{r['imagens']} de {r['clipes']} frames\n" + "\n".join(r["pastas"] + r["avisos"]))
            return 0 if r["imagens"] == r["clipes"] else 1
        if a.cmd == "resolve":
            cfg = carregar_projeto(Path(a.projeto))
            raiz = raiz_destino(cfg, a.pasta)
            if a.rolo and not a.diaria:
                raise Falhou("--rolo precisa de --diaria")
            dias = [a.diaria] if a.diaria else sorted(diarias_existentes([raiz]))
            if a.premiere:
                print(texto_premiere([premiere_diaria(
                    cfg, [raiz / d / PASTA_REL], d, a.rolo, a.so_brutos, not a.sem_sync,
                    lambda m, k, t: print(f"  {m}" + (f" {k}/{t}" if t else ""), flush=True),
                    gravar=not a.saida, saida=Path(a.saida) if a.saida else None) for d in dias]))
                return 0
            R = montar_resolve(cfg, raiz, dias, a.rolo, not a.sem_sync, a.projeto_resolve,
                               "TESTE " if a.teste else "", a.simular,
                               lambda m, k, t: print(f"  {m}" + (f" {k}/{t}" if t else ""), flush=True),
                               a.so_brutos)
            if a.json:
                gravar_json(Path(a.json), R)
            print(texto_resolve(R))
            return 0
        if a.cmd == "renumerar":
            cfg = carregar_projeto(Path(a.projeto))
            if any(x.count("=") != 1 for x in a.trocar) or len({x.split("=")[0] for x in a.trocar}) != len(a.trocar):
                raise Falhou("use VELHO=NOVO, um por cartão (ex.: A010=A009)")
            R = renumerar(cfg, [raiz_destino(cfg, x) for x in a.pasta], dict(x.split("=") for x in a.trocar), not a.sim)
            for x in R["plano"]:
                print(f"  {x['hd']} · {x['diaria']} · {x['de']} → {x['para']}"
                      + ("" if x["pasta_de"] == x["pasta_para"] else f"   (pasta {x['pasta_de']} → {x['pasta_para']})"))
            print("só simulei: repita com --sim para fazer" if R["simulado"] else
                  f"feito. Índice e relatórios de antes em {R['copia']}")
            return 0
        if a.cmd == "compilar-xxh64":
            print(compilar_xxh64(Path(a.saida), universal=MAC))
            return 0
        if a.cmd == "verificar":
            return 1 if verificar(Path(a.pasta)) else 0
        if a.cmd == "relatorio":
            cfg = carregar_projeto(Path(a.projeto))
            raizes = [raiz_destino(cfg, x) for x in a.pasta]
            r = refazer_relatorios(cfg, [x for x in raizes if x.is_dir()])
            print("\n".join(["log copiado: " + x for x in r["copiados"]] + ["refeito: " + x for x in r["feitos"]])
                  or "nenhuma diária encontrada")
            return 0
        pj = Path(getattr(a, "projeto", None) or Path(__file__).with_name("projeto.json")).expanduser()
        if getattr(a, "criar", False) and not pj.exists():
            pj.parent.mkdir(parents=True, exist_ok=True)
            gravar_json(pj, projeto_modelo(pj.parent.name))
        cfg = carregar_projeto(pj)
        app(cfg, getattr(a, "porta", 8765), not getattr(a, "sem_navegador", False))
        return 0
    except Falhou as e:
        print(f"FALHOU: {e}", file=sys.stderr)
        return 1


PAGINA = r"""<!DOCTYPE html><html lang="pt-BR"><head><meta charset="utf-8"><title>Descarga</title>
<meta name="viewport" content="width=device-width,initial-scale=1">
<script>
const sisClaro=matchMedia("(prefers-color-scheme: light)"),tema=()=>localStorage.getItem("tema")||"auto";
function porTema(){const t=tema();document.documentElement.dataset.tema=t==="auto"?(sisClaro.matches?"claro":"escuro"):t}
sisClaro.addEventListener("change",porTema);porTema();
</script>
<style>
:root{--bg:#111315;--card:#1b1e21;--line:#2c3035;--tx:#e8e8e6;--mu:#8d9399;--ok:#2fbf5b;--av:#e0a526;--er:#ff4d5e;--ac:#4c9fff;
 --tit:#c3c8cd;--tx2:#d2d5d8;--bd:#41474e;--sel:#1d2a3a;--cx:#0e1012;--b2:#2a2f35;--pg:#5a1f26;--pgt:#ffd5da;--foco:#a9d0ff;
 --cam:#8fc3ff;--camb:#2d4a6b;--som:#c6a1ff;--somb:#4a3868;--des:#7fdc9c;--desb:#2c5b3b;--jan:#23272b;--janb:#454b52;--dia:#16191b;--diah:#1d2124;
 --okf:#14532a;--okt:#c8ffd8;--avf:#3b2d0c;--avt:#ffd98a;--erf:#3d1117;--ert:#ffb3bc;--veu:rgba(0,0,0,.66);--som2:rgba(0,0,0,.6);color-scheme:dark}
:root[data-tema=claro]{--bg:#f1f2f4;--card:#fff;--line:#d3d7dc;--tx:#1b1e21;--mu:#5a6169;--ok:#157a37;--av:#8a5a00;--er:#c4182b;--ac:#1f6fd0;
 --tit:#3d444b;--tx2:#333a41;--bd:#9aa2ab;--sel:#e2eefc;--cx:#f7f8f9;--b2:#e2e5e9;--pg:#b3202f;--pgt:#fff;--foco:#0a4fa8;
 --cam:#15549f;--camb:#a9c9ee;--som:#6a3bb0;--somb:#cfbbee;--des:#17693a;--desb:#a5d6b7;--jan:#fff;--janb:#b9bfc6;--dia:#fafbfc;--diah:#eef1f4;
 --okf:#d3f3dd;--okt:#0c4a22;--avf:#fdeec6;--avt:#5f3f00;--erf:#fde0e3;--ert:#8c0f1e;--veu:rgba(20,24,28,.45);--som2:rgba(20,24,28,.25);color-scheme:light}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--tx);font:16px/1.45 -apple-system,BlinkMacSystemFont,"Helvetica Neue",sans-serif}
header{padding:18px 28px;border-bottom:1px solid var(--line);display:flex;align-items:baseline;gap:16px;flex-wrap:wrap}
header h1{font-size:22px;margin:0;letter-spacing:.02em}header .esp{color:var(--mu);font-size:14px}
main{display:grid;grid-template-columns:minmax(420px,1fr) minmax(380px,1fr);gap:20px;padding:20px 28px;max-width:1500px}
@media(max-width:980px){main{grid-template-columns:1fr}}
section{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:20px 22px}
section.ok{border:2px solid var(--ok)}section.av{border:2px solid var(--av)}section.er{border:2px solid var(--er)}
h2{font-size:14px;text-transform:uppercase;letter-spacing:.08em;color:var(--tit);margin:0 0 12px;font-weight:700}
.vols{display:flex;flex-direction:column;gap:6px}
.vol{display:flex;align-items:center;gap:10px;padding:13px 14px;font-size:17px;border:1px solid var(--line);border-radius:8px;cursor:pointer;user-select:none}
.vol:hover{border-color:var(--bd)}.vol.sel{border-color:var(--ac);background:var(--sel)}
.vol .nm{font-weight:600;flex:1}.vol .tp{font-size:11.5px;color:var(--mu);padding:1px 7px;border:1px solid var(--line);border-radius:20px}
.vol .tm{font-size:12px;color:var(--mu);font-variant-numeric:tabular-nums;min-width:120px;text-align:right}
.tp.camera,.tp.camera.Sony{color:var(--cam);border-color:var(--camb)}.tp.som{color:var(--som);border-color:var(--somb)}.tp.destino{color:var(--des);border-color:var(--desb)}
label.f{display:block;margin:12px 0 5px;color:var(--mu);font-size:14px}
textarea{resize:vertical;min-height:70px}
.gficha{display:grid;grid-template-columns:280px 1fr 44px;gap:8px;margin-bottom:6px;max-width:900px}
.gficha input{padding:8px 10px;font-size:15px}
input,select,textarea{background:var(--cx);color:var(--tx);border:1px solid var(--line);border-radius:8px;padding:10px 12px;font:inherit;width:100%}
.lin{display:flex;gap:10px}.lin>*{flex:1}
.prev{margin-top:14px;padding:12px;border-radius:8px;background:var(--cx);border:1px dashed var(--line);font-variant-numeric:tabular-nums}
.prev b{font-size:20px}.prev .cam{color:var(--mu);font-size:12.5px;word-break:break-all}
.aviso{color:var(--av)}.erro{color:var(--er)}.ok{color:var(--ok)}
button{font:inherit;font-weight:600;border:0;border-radius:8px;padding:11px 18px;cursor:pointer;background:#1f6fd0;color:#fff}
button.sec{background:var(--b2);color:var(--tx)}button.perigo{background:var(--pg);color:var(--pgt)}button:disabled{opacity:.4;cursor:default}
.go{margin-top:18px;width:100%;font-size:24px;padding:22px;border-radius:12px;letter-spacing:.01em}
.barra{height:22px;background:var(--cx);border-radius:8px;overflow:hidden;border:1px solid var(--line);margin:10px 0 6px}
.barra i{display:block;height:100%;background:var(--ac);width:0;transition:width .4s}
.fase{font-size:22px;font-weight:700}.num{font-variant-numeric:tabular-nums;color:var(--mu);font-size:14px}
.pct{font-size:64px;font-weight:800;line-height:1.05;margin-top:12px;font-variant-numeric:tabular-nums}
.banner{margin-top:16px;padding:38px 20px;border-radius:14px;font-size:44px;font-weight:900;text-align:center;letter-spacing:.02em;line-height:1.1}
.banner small{display:block;font-size:16px;font-weight:500;margin-top:12px;letter-spacing:0;line-height:1.4}
.banner.ok{background:var(--okf);color:var(--okt);border:2px solid var(--ok)}.banner.av{background:var(--avf);color:var(--avt);border:1px solid var(--av)}
.banner.er{background:var(--erf);color:var(--ert);border:1px solid var(--er)}
pre{background:var(--cx);border:1px solid var(--line);border-radius:7px;padding:8px 10px;font-size:11.5px;max-height:170px;overflow:auto;white-space:pre-wrap;color:var(--mu)}
table{width:100%;border-collapse:collapse;font-size:14px}th,td{text-align:left;padding:5px 6px;border-bottom:1px solid var(--line)}th{color:var(--mu);font-weight:600}
td.n{text-align:right;font-variant-numeric:tabular-nums}.acoes{display:flex;gap:8px;margin-top:12px;flex-wrap:wrap}
.chk{display:flex;align-items:center;gap:10px;padding:11px 14px;font-size:17px;border:1px solid var(--line);border-radius:8px;margin-bottom:6px;cursor:pointer}
.chk input{width:20px;height:20px}.chk .tm{margin-left:auto;color:var(--mu);font-size:12px}
.span2{grid-column:1/-1}
[hidden]{display:none!important}
header .dir{margin-left:auto;display:flex;gap:8px}header select{width:auto;font-size:14px}
.tp.hd{color:var(--mu)}
#editor{padding:20px 28px;max-width:1500px}#editor section{margin-bottom:16px}
.gf{display:grid;grid-template-columns:130px 1.3fr 78px 80px 1.7fr 1.2fr 190px;gap:8px;align-items:center;margin-bottom:8px}
.gf.cab{color:var(--mu);font-size:13px;margin-bottom:4px}.gf input,.gf select{padding:8px 10px;font-size:15px}
.gf .bt{display:flex;gap:4px;align-items:center}.gf .bt button{padding:7px 10px;font-size:14px}
.trava{font-size:11.5px;color:var(--av)}input:disabled,select:disabled{opacity:.55}
.ajuda{color:var(--mu);font-size:13.5px;margin:6px 0 0}
button:focus-visible{outline:3px solid var(--foco);outline-offset:2px}
.veu{position:fixed;inset:0;z-index:20;background:var(--veu);display:flex;align-items:center;justify-content:center;padding:24px}
.jan{width:100%;max-width:560px;max-height:100%;overflow:auto;background:var(--jan);border:1px solid var(--janb);border-radius:14px;padding:26px 28px;box-shadow:0 24px 60px var(--som2)}
.jan h3{margin:0 0 10px;font-size:24px;line-height:1.25;overflow-wrap:anywhere}.jan p{margin:0 0 10px;color:var(--tx2);white-space:pre-line;overflow-wrap:anywhere}
.jan .op{display:flex;flex-direction:column;gap:8px;margin-top:18px}.jan .op button{width:100%;text-align:left;padding:13px 18px}
.jan .op small{display:block;font-size:14px;font-weight:400;margin-top:2px}
.prog{margin-top:14px;padding:14px 18px;border:1px solid var(--line);border-radius:10px;background:var(--cx)}
.prog .t{display:flex;flex-wrap:wrap;justify-content:space-between;gap:4px 16px;font-size:18px;font-weight:700;font-variant-numeric:tabular-nums}
.prog .barra{height:14px;background:var(--card)}
#avisos{position:fixed;right:28px;bottom:28px;z-index:10;width:calc(100% - 56px);max-width:460px}
.cartaz{background:var(--jan);border:1px solid var(--janb);border-left:6px solid var(--ok);border-radius:12px;padding:18px 20px;box-shadow:0 18px 48px var(--som2)}
.cartaz.av{border-left-color:var(--av)}.cartaz.er{border-left-color:var(--er)}
.cartaz b{display:block;font-size:18px}.cartaz p{margin:4px 0 0;font-size:15px;color:var(--tx2);overflow-wrap:anywhere}
.cartaz ul{margin:8px 0 0;padding-left:18px;max-height:150px;overflow:auto;font-size:14px;color:var(--tx2);overflow-wrap:anywhere}
.dia{border:1px solid var(--line);border-radius:10px;margin-bottom:8px;overflow:hidden;background:var(--dia)}
.dia>button{width:100%;display:grid;grid-template-columns:24px minmax(150px,1.2fr) minmax(90px,.8fr) minmax(90px,.8fr) minmax(200px,1.6fr);gap:12px;align-items:center;text-align:left;background:transparent;color:var(--tx);border-radius:0;min-height:54px;font-weight:400;font-variant-numeric:tabular-nums}
.dia>button:hover{background:var(--diah)}.dia>button:focus-visible{outline-offset:-3px}
.dia>button b{font-size:18px}.dia .seta{font-size:22px;line-height:1;color:var(--mu)}.dia .sit{font-weight:700}
.dia .tab{overflow-x:auto;padding:0 18px 10px 50px}.dia td,.dia th{white-space:nowrap}.dia tr:last-child td{border-bottom:0}
</style></head><body>
<header><h1 id="tit">Descarga</h1><span class="esp" id="esp"></span>
<span class="dir"><button id="bNova" hidden></button><select id="tema" aria-label="Aparência do app" title="Aparência do app"><option value="auto">Igual ao Mac</option><option value="claro">Claro</option><option value="escuro">Escuro</option></select><button class="sec" id="bProj" title="Editar o projeto, abrir outro ou criar um novo (⌘,)">Projeto…</button></span></header>
<div id="editor" hidden></div>
<div id="avisos" role="status"></div>
<main>
<section>
 <h2>1 · Cartão (origem)</h2>
 <div class="vols" id="origens"></div>
 <label class="f">ou cole o caminho de uma pasta</label>
 <input id="origemManual" placeholder="/Volumes/Untitled">
 <h2 style="margin-top:20px">2 · O que é</h2>
 <div class="lin"><div><label class="f">Fonte</label><select id="fonte"></select></div>
 <div style="max-width:170px"><label class="f">Equipe</label><select id="equipe"></select><datalist id="dlEquipesC"></datalist></div></div>
 <div class="lin" style="margin-top:8px"><div><label class="f">Data da diária <span id="dicaData" class="ajuda" style="font-weight:400"></span></label><input type="date" id="data"></div>
 <div style="max-width:110px"><label class="f">Diária nº</label><input type="number" id="ndiaria" min="1" placeholder="auto"></div>
 <div style="max-width:110px"><label class="f">Cartão nº</label><input type="number" id="ncartao" min="1" max="9999" placeholder="auto" title="Deixe vazio para o app numerar. Digite o número da etiqueta se ele sair diferente."></div></div>
 <h2 style="margin-top:20px">3 · Destinos (no mínimo <span id="minc">2</span>)</h2>
 <div id="destinos"></div>
 <div class="lin" style="margin-top:4px"><input id="extra" placeholder="outra pasta de destino (ex.: /Volumes/RAID/BACKUP)"><button class="sec" style="flex:0 0 auto" id="addExtra">Adicionar</button></div>
 <div class="prev" id="prev">Escolha o cartão, a fonte e os destinos.</div>
 <button class="go" id="go" disabled>Descarregar</button>
</section>
<section id="jobsec">
 <h2>Andamento</h2>
 <div id="job"><p class="num">Nenhuma descarga rodando.</p></div>
</section>
<section class="span2">
 <div style="display:flex;align-items:center;gap:12px;margin-bottom:10px"><h2 style="margin:0;flex:1">Já descarregado (destinos marcados)</h2>
 <button class="sec" id="confTudo" title="Relê a mídia de todas as diárias nos HDs marcados e compara com o que foi lido do cartão">Conferir tudo de novo</button>
 <button class="sec" id="refazer" title="Relê as planilhas LOG_*.csv e refaz os relatórios de todas as diárias nos destinos marcados">Refazer relatórios (puxa as notas do log)</button></div>
 <div id="cProg" class="prog" style="margin-bottom:12px" hidden><div class="t"><span id="cMsg"></span><span id="cConta"></span></div>
  <div class="barra"><i id="cBar"></i></div><div class="acoes"><button class="sec" id="cCancelar">Cancelar a conferência</button></div></div>
 <div id="hist"></div>
</section>
<section class="span2" id="secDiaria" hidden>
 <div style="display:flex;align-items:center;gap:12px;margin-bottom:10px"><h2 style="margin:0;flex:1">Relatório da diária para a equipe</h2>
 <select id="dSel" style="width:auto;min-width:230px"></select></div>
 <div class="lin" id="dGeral"><div><label class="f">Locação</label><input id="dLoc" placeholder="ex.: Mercado central"></div>
 <div><label class="f">Equipe</label><input id="dEq" placeholder="ex.: equipe 1"></div></div>
 <div id="dEquipes"></div>
 <div id="dCartoes" hidden style="margin-top:12px"><label class="f">Cartões: número e equipe de cada um</label>
  <div id="dCartoesL"></div>
  <div class="acoes" style="margin-top:6px"><button class="sec" id="dOnda">Achar com que câmera casa cada som</button>
  <span class="num" id="dOndaMsg"></span></div>
  <p class="num">A câmera vai para a equipe do gravador com que ela casa no som. Troque à mão quando precisar; a troca
  vale por cima da onda e só muda os relatórios (a mídia fica como está).</p></div>
 <label class="f" style="margin-top:10px;display:block">Nota do logger (vai no PDF e no texto)</label>
 <textarea id="dNota" rows="3" placeholder="o que a equipe precisa saber do dia: problemas, trocas de cartão, chuva…"></textarea>
 <div class="acoes"><button id="dPdf" title="Salva os dados e gera RESUMO_Dnn.pdf em 00_RELATORIOS, em todos os HDs">Gerar PDF</button>
 <button id="dFrames" title="Gera FRAMES_Dnn.pdf: um frame por clipe com nome, TC, hora e duração, em todos os HDs">Folha de frames (PDF)</button>
 <button id="dBurnin" title="Gera a pasta FRAMES_Dnn com um JPG de 1920 px por clipe (cartão e clipe no nome do arquivo), com nome, TC, câmera e data gravados na imagem, em todos os HDs">Frames com burn-in (JPG)</button>
 <button class="sec" id="dCopiar">Copiar texto para o WhatsApp</button><button class="sec" id="dMostrar" disabled>Mostrar PDF no Finder</button>
 <button class="sec" id="dSalvar">Só salvar os dados</button></div>
 <div id="dProg" class="prog" hidden><div class="t"><span id="fMsg"></span><span id="fConta"></span></div>
  <div class="barra"><i id="fBar"></i></div><div class="num" id="fQual"></div></div>
 <pre id="dTexto" style="margin-top:12px;max-height:260px"></pre>
</section>
<section class="span2" id="secResolve" hidden>
 <div style="display:flex;align-items:center;gap:12px;margin-bottom:10px"><h2 style="margin:0;flex:1">Mandar para a edição</h2>
 <span id="rStatus" class="num"></span><button class="sec" id="rConferir" style="flex:0 0 auto">Conferir conexão</button></div>
 <div class="lin" style="margin-bottom:10px"><div><label class="f">Programa</label><select id="rProg">
  <option value="resolve">DaVinci Resolve (no projeto aberto)</option>
  <option value="premiere">Premiere Pro (arquivo XML para importar)</option></select></div>
 <div id="rProjBox"><label class="f">Projeto no Resolve</label><input id="rProj" placeholder="o projeto aberto"></div></div>
 <div class="lin"><div><label class="f">O que incluir</label><select id="rEscopo">
  <option value="projeto">Todos os brutos do projeto (todas as diárias)</option>
  <option value="diaria" selected>Só a diária escolhida acima</option>
  <option value="cartao">Só um cartão da diária escolhida acima</option></select></div>
 <div id="rRoloBox" hidden style="max-width:160px"><label class="f">Cartão</label><select id="rRolo"></select></div></div>
 <div class="lin" style="margin-top:10px"><div><label class="f">O que fazer</label><select id="rEtapa">
  <option value="brutos">Só mandar os brutos (bins)</option>
  <option value="sync" selected>Mandar os brutos e montar a timeline de sync</option></select></div></div>
 <div id="rSyncBox"><label class="f" style="display:flex;gap:8px;align-items:center"><input type="checkbox" id="rSync" checked style="width:auto">
 Sincronizar câmera e som pela forma de onda (quadro mais próximo; onde a onda falha, pelos clipes do mesmo WAV ou vizinhos)</label>
 <p class="num">Uma timeline por diária em <b>02-ASSIST</b>, começando em 00:00:00:00, cada clipe no seu TC. Com duas
 equipes, uma timeline por equipe, e cada câmera só sincroniza com o som da própria equipe.<span class="soResolve"> Clipe que já
 está na timeline não sai do lugar.</span></p></div>
 <p class="num soResolve">Os brutos vão para <b>01-BRUTO/diária/fonte/cartão</b>. O que já está lá não é importado de novo: dá para
 mandar só os brutos agora e montar a timeline depois.</p>
 <p class="num soPremiere">Grava <b>PREMIERE_diária.xml</b> em 00_RELATORIOS de cada HD, apontando para a mídia daquele HD. No
 Premiere: File › Import. Os bins são os mesmos do Resolve (<b>01-BRUTO/diária/fonte/cartão</b>). O Premiere não junta com o que
 já foi importado: escolha só os brutos ou os brutos com a timeline, não os dois.</p>
 <div class="acoes"><button id="rMontar">Mandar brutos e montar timeline</button></div>
 <pre id="rLog" style="margin-top:12px;max-height:260px"></pre>
 <div class="acoes"><button class="sec" id="rMostrar" hidden>Mostrar XML no Finder</button></div>
</section>
</main>
<script>
const T="__TOKEN__";
let E=null, origem=null, plano=null, pedindo=false, tocou=false, assinatura="", novoExtra=null, projSig="", hojeVisto="", dataMexida=false;
const $=id=>document.getElementById(id);
const H=n=>{if(!n)return"0 B";const u=["B","KB","MB","GB","TB"];let i=0;while(n>=1024&&i<4){n/=1024;i++}return(i<2?n.toFixed(0):n.toFixed(1)).replace(".",",")+" "+u[i]};
const D=s=>{if(s==null)return"–";s=Math.round(s);const h=Math.floor(s/3600),m=Math.floor(s%3600/60),x=s%60;return(h?h+"h":"")+String(m).padStart(h?2:1,"0")+"m"+String(x).padStart(2,"0")+"s"};
function el(t,a={},...f){const e=document.createElement(t);for(const k in a){if(k==="class")e.className=a[k];else if(k.startsWith("on"))e[k]=a[k];else e.setAttribute(k,a[k])}for(const x of f)if(x!=null)e.append(x.nodeType?x:document.createTextNode(String(x)));return e}
async function api(c,b){const r=await fetch(c+"?t="+T,{method:b?"POST":"GET",headers:{"Content-Type":"application/json","X-Token":T},body:b?JSON.stringify(b):undefined});return r.json()}
function destinosSel(){return [...document.querySelectorAll("#destinos input:checked")].map(x=>x.value)}
function origemAtual(){return $("origemManual").value.trim()||origem}

// Pergunta do app: cada botão diz o que faz. Devolve o valor do botão; Esc devolve null (nunca faz nada).
// opções: [valor, texto, classe, explicação]. O foco começa na "nao", a que não faz nada: Enter sem ler não estraga.
let pgAberta=null;
function perguntar(titulo,textos,opcoes){
 if(pgAberta)pgAberta.fechar(null);
 return new Promise(ok=>{
  const antes=document.activeElement,larga=opcoes.some(o=>o[3]);
  const bts=opcoes.map(([v,tx,cls,det])=>el("button",{class:cls||"",onclick:()=>fechar(v)},tx,det?el("small",{},det):null));
  const jan=el("div",{class:"jan",role:"alertdialog","aria-modal":"true","aria-labelledby":"pgT","aria-describedby":"pgP"},el("h3",{id:"pgT"},titulo),
   el("div",{id:"pgP"},...textos.map(x=>el("p",{},x))),el("div",{class:larga?"op":"acoes"},...bts));
  const veu=el("div",{class:"veu"},jan);
  const tecla=e=>{if(e.key==="Escape"){e.preventDefault();fechar(null)}
   else if(e.key==="Tab"){e.preventDefault();const i=bts.indexOf(document.activeElement);bts[(i+(e.shiftKey?-1:1)+bts.length)%bts.length].focus()}};
  function fechar(v){if(pgAberta!==eu)return;pgAberta=null;document.removeEventListener("keydown",tecla,true);veu.remove();if(antes&&antes.isConnected)antes.focus();ok(v)}
  const eu={fechar,tipo:""};pgAberta=eu;
  document.addEventListener("keydown",tecla,true);document.body.append(veu);(bts[opcoes.findIndex(o=>o[0]==="nao")]||bts[0]).focus();
 });
}
// Janela com campos. salvar() devolve o texto do erro (a janela fica aberta) ou nada (fecha).
function formulario(titulo,corpo,botao,salvar){
 if(pgAberta)pgAberta.fechar(null);
 const antes=document.activeElement,erro=el("p",{class:"erro",role:"alert"}),ok=el("button",{type:"submit"},botao);
 const jan=el("form",{class:"jan",role:"dialog","aria-modal":"true","aria-label":titulo},el("h3",{},titulo),...corpo,erro,
  el("div",{class:"acoes"},ok,el("button",{type:"button",class:"sec",onclick:()=>eu.fechar()},"Cancelar")));
 const veu=el("div",{class:"veu"},jan);
 const tecla=e=>{if(e.key==="Escape"){e.preventDefault();eu.fechar();return}if(e.key!=="Tab")return;
  const c=[...jan.querySelectorAll("input,select,button")],i=c.indexOf(document.activeElement);e.preventDefault();c[(i+(e.shiftKey?-1:1)+c.length)%c.length].focus()};
 const eu={tipo:"",fechar(){if(pgAberta!==eu)return;pgAberta=null;document.removeEventListener("keydown",tecla,true);veu.remove();if(antes&&antes.isConnected)antes.focus()}};
 jan.onsubmit=async e=>{e.preventDefault();ok.disabled=true;try{const r=await salvar();if(r)erro.textContent=r;else eu.fechar()}catch(x){erro.textContent="o app não respondeu: "+x}ok.disabled=false};
 pgAberta=eu;document.addEventListener("keydown",tecla,true);document.body.append(veu);jan.querySelector("input,select").focus();
}
// Aviso no canto: um por vez, fica até a pessoa fechar. acoes: [texto, função, classe]
function avisar(tipo,titulo,texto,lista=[],acoes=[]){
 const box=$("avisos"),sai=()=>{box.innerHTML=""};box.innerHTML="";
 box.append(el("div",{class:"cartaz "+tipo},el("b",{},titulo),texto?el("p",{},texto):null,
  lista.length?el("ul",{},...lista.map(x=>el("li",{},x))):null,
  el("div",{class:"acoes"},...acoes.map(([tx,f,c])=>el("button",{class:c||"",onclick:()=>{sai();f()}},tx)),el("button",{class:"sec",onclick:sai},"Fechar"))));
}

async function atualizar(){
 try{E=await api("/api/estado")}catch(e){$("job").innerHTML="<p class=erro>O motor do app parou. Feche e abra o Descarga de novo.</p>";return}
 const P=E.projeto,esp=P.especificacao||{},v=esp.video||{};
 $("tit").textContent="Descarga · "+P.projeto;
 $("esp").textContent=[P.producao,v.largura?v.largura+"x"+v.altura:null,v.fps?((FPS.find(x=>x[0]===v.fps)||[0,v.fps])[1])+" fps":null,(P.hash||"md5").toUpperCase()+(P.conferir_origem?" + cartão":""),E.ffprobe?"ffprobe ok":"sem ffprobe (relatório sem TC)"].filter(Boolean).join(" · ");
 $("minc").textContent=P.copias_minimas;
 $("bNova").hidden=!E.nova;if(E.nova)$("bNova").textContent="Atualizar para "+E.nova.versao;
 const sig=E.projeto_caminho+JSON.stringify([P.fontes,P.equipes]);
 if(sig!==projSig){const ant=$("fonte").value;$("fonte").innerHTML="";for(const f of P.fontes)$("fonte").append(el("option",{value:f.id},f.nome));$("fonte").append(el("option",{value:"+"},"+ Nova câmera, som ou outra fonte…"));
  if(P.fontes.some(f=>f.id===ant))$("fonte").value=ant;if(!projSig){$("data").value=E.hoje;dataMexida=false}projSig=sig;assinatura="";
  $("dlEquipesC").innerHTML="";for(const q of equipesP())$("dlEquipesC").append(el("option",{value:q}));
  $("equipe").innerHTML="";for(const [v,x] of [["","nenhuma"],...equipesP().map(q=>[q,q]),["+","+ Nova equipe…"]])$("equipe").append(el("option",{value:v},x));equipeDaFonte()}
 if(E.hoje!==hojeVisto){if(!dataMexida&&!plano&&$("data").value!==E.hoje){$("data").value=E.hoje;assinatura=""}hojeVisto=E.hoje}
 $("dicaData").textContent="· sai dos clipes";
 const assin=JSON.stringify(E.volumes.concat(E.extras||[]).map(v=>[v.caminho,v.tipo,v.livre==null?null:Math.round(v.livre/1e10)]));
 if(assin!==assinatura){assinatura=assin;desenharOrigens();desenharDestinos()}
 desenharJob();desenharHist();desenharDiarias();desenharFrames();desenharConf();desenharResolve();nativo();
}
function nativo(){
 const h=window.webkit&&window.webkit.messageHandlers&&window.webkit.messageHandlers.descarga;if(!h)return;
 const j=E.job,R=(j&&j.resultado)||{};
 h.postMessage({tema:tema(),titulo:"Descarga · "+E.projeto.projeto,job:!!j,rodando:!!(j&&j.fase!=="fim"),pct:j&&j.total?100*j.feito/j.total:0,
  fase:j?j.fase:"",fim:j&&j.fase==="fim"?[j.rolo,j.diaria,j.status,j.msg].join("|"):"",pode:!!R.pode_formatar,projeto:E.projeto_caminho});
}
function desenharOrigens(){
 const box=$("origens");box.innerHTML="";
 const vs=E.volumes.filter(v=>v.tipo!=="destino"&&!destinosSel().includes(v.caminho));
 if(!vs.length)box.append(el("p",{class:"num"},"Nenhum cartão montado."));
 for(const v of vs){
  box.append(el("div",{class:"vol"+(origem===v.caminho?" sel":""),onclick:()=>{origem=v.caminho;$("origemManual").value="";
   const F=E.projeto.fontes,lembrada=(E.prefs.fonte_por_cartao||{})[v.nome];
   dataMexida=false;
   const f=F.find(x=>x.id===v.fonte)||F.find(x=>x.id===lembrada)
    ||(v.tipo.startsWith("camera")&&F.find(x=>x.tipo==="camera"))||(v.tipo==="som"&&F.find(x=>x.tipo==="som"));
   if(f)$("fonte").value=f.id;equipeDaFonte();
   desenharOrigens();desenharDestinos();planejar()}},
   el("span",{class:"nm"},v.nome),el("span",{class:"tp "+v.tipo},v.tipo),el("span",{class:"tm"},H(v.usado)+" usados")));
 }
}
function desenharDestinos(){
 const box=$("destinos"),marcados=new Set(tocou?destinosSel():(E.prefs.destinos||[]));box.innerHTML="";
 for(const v of E.volumes.concat(E.extras||[])){ if(v.caminho===origemAtual())continue;
  const cb=el("input",{type:"checkbox",value:v.caminho});cb.checked=marcados.has(v.caminho)||v.caminho===novoExtra;cb.onchange=()=>{tocou=true;desenharOrigens();planejar()};
  box.append(el("label",{class:"chk"},cb,el("b",{},v.nome),el("span",{class:"tp "+v.tipo,style:"font-size:11px;color:var(--mu)"},v.tipo==="destino"?"já tem o projeto":""),el("span",{class:"tm"},v.livre==null?"não montado":H(v.livre)+" livres")));
 }
 if(!E.volumes.length&&!(E.extras||[]).length)box.append(el("p",{class:"num"},"Nenhum HD montado."));
}
function nCartao(){const n=$("ncartao").value.trim(),f=((E&&E.projeto.fontes)||[]).find(x=>x.id===$("fonte").value);return n&&f?f.rolo+n.padStart(3,"0"):null}
const equipesP=()=>[...new Set([...E.projeto.fontes.map(f=>f.equipe),...(E.projeto.equipes||[])].filter(Boolean))];
let fonteAntes="",equipeAntes="";  // para onde voltar se a pessoa abre "+ Nova…" e cancela
function equipeDaFonte(){$("ncartao").value="";const f=((E&&E.projeto.fontes)||[]).find(x=>x.id===$("fonte").value);$("equipe").value=(f&&f.equipe)||"";fonteAntes=$("fonte").value;equipeAntes=$("equipe").value}
let denovo=false;  // mudou alguma coisa enquanto o cartão era lido: o plano sai de novo
let confirmou="";  // o que o logger confirmou, palavra por palavra: se o plano muda, confirma de novo
const semConfirmar=()=>!!plano&&!!plano.confirmar.length&&confirmou!==JSON.stringify(plano.confirmar);
function caixaConfirmar(p){
 if(!plano.confirmar.length)return;
 const cb=el("input",{type:"checkbox",style:"width:auto"});cb.checked=!semConfirmar();
 cb.onchange=()=>{confirmou=cb.checked?JSON.stringify(plano.confirmar):"";botaoDescarregar()};
 const ac=el("div",{class:"acoes"}),f=E.projeto.fontes.find(x=>x.id===plano.fonte_sugerida);
 if(f&&f.id!==plano.fonte.id)ac.append(el("button",{class:"sec",onclick:()=>{$("fonte").value=f.id;equipeDaFonte();planejar()}},"Usar "+f.nome));
 if(plano.data_clipes&&plano.data_clipes!==plano.data)ac.append(el("button",{class:"sec",onclick:()=>{dataMexida=false;$("ndiaria").value="";planejar()}},"Usar a data dos clipes"));
 p.append(el("div",{class:"erro",role:"alert",style:"margin-top:10px"},"Isto não bate:",el("ul",{style:"margin:4px 0"},...plano.confirmar.map(x=>el("li",{},x)))),ac,
  el("label",{class:"chk",style:"margin-top:8px"},cb,"Conferi, e está certo como escolhi"));
}
function botaoDescarregar(){
 $("go").disabled=!plano||!!plano.ja_descarregado.length||plano.curto||semConfirmar()||!!(E.job&&E.job.fase!=="fim");
 $("go").textContent=$("go").disabled?"Descarregar":"Descarregar  "+plano.rolo+"  →  "+plano.diaria;
}
async function planejar(){
 const o=origemAtual(),ds=destinosSel();plano=null;$("go").disabled=true;$("go").textContent="Descarregar";
 if(!o||!ds.length){$("prev").textContent="Escolha o cartão, a fonte e os destinos.";return}
 if(pedindo){denovo=true;return}
 pedindo=true;denovo=false;$("prev").textContent="lendo o cartão…";
 let r;try{r=await api("/api/planejar",{origem:o,fonte:$("fonte").value,equipe:$("equipe").value,destinos:ds,data:dataMexida?$("data").value:"",n_diaria:$("ndiaria").value||null,rolo:nCartao()})}catch(e){r={erro:"o app não respondeu: "+e}}
 pedindo=false;if(denovo)return planejar();
 const p=$("prev");p.innerHTML="";
 if(r.erro){p.append(el("span",{class:"erro"},r.erro));return}
 plano=r.plano;if(!dataMexida)$("data").value=plano.data;
 p.append(el("div",{},el("b",{},plano.rolo)," → ",el("b",{},plano.diaria),(plano.equipe?"  ·  equipe "+plano.equipe:"")+"  ·  "+plano.arquivos+" arquivos · "+H(plano.bytes)));
 p.append(el("div",{class:"cam"},plano.destinos[0]+"/"+plano.diaria+"/"+plano.fonte.pasta+"/"+plano.rolo+"/"));
 const curto=ds.filter(d=>r.plano.livre[d]<plano.bytes+1073741824);
 if(curto.length)p.append(el("div",{class:"erro"},"Sem espaço em: "+curto.join(", ")));
 if(ds.length<E.projeto.copias_minimas)p.append(el("div",{class:"aviso"},"Só "+ds.length+" destino(s): vai copiar, mas não vai liberar para formatar."));
 for(const av of plano.avisos||[])p.append(el("div",{class:"aviso",style:"margin-top:8px"},"⚠ "+av));
 for(const j of plano.ja_descarregado){
  p.append(el("div",{class:"aviso",style:"margin-top:8px"},"⚠ Este cartão JÁ foi descarregado como "+j.rolo+" ("+j.diaria+", "+(j.interrompido?"parou no meio":j.status)+(j.pode_formatar?", conferido":"")+")."));
  p.append(el("div",{class:"acoes"},el("button",{class:"sec",onclick:()=>iniciar({rolo:j.rolo,n_diaria:parseInt(j.diaria.slice(1)),data:"20"+j.diaria.slice(-6,-4)+"-"+j.diaria.slice(-4,-2)+"-"+j.diaria.slice(-2)})},"Retomar/conferir como "+j.rolo),
   el("button",{class:"perigo",onclick:()=>iniciar({confirmar_repetido:true})},"Copiar como rolo novo "+plano.rolo)));
 }
 plano.curto=!!curto.length;caixaConfirmar(p);botaoDescarregar();
}
async function iniciar(extra={}){
 const b=Object.assign({origem:origemAtual(),fonte:$("fonte").value,equipe:$("equipe").value,destinos:destinosSel(),data:dataMexida?$("data").value:"",n_diaria:$("ndiaria").value||null,rolo:nCartao(),confirmado:plano&&!semConfirmar()?plano.confirmar:[]},extra);
 if(extra.rolo)b.confirmar_repetido=true;
 $("go").disabled=true;const r=await api("/api/iniciar",b);
 if(r.erro){alert(r.erro);$("go").disabled=false;return}
 $("ncartao").value="";atualizar();
}
let assinJob="",assinHist="";
const jaForam=j=>"A descarga continua enquanto você decide. "+(j.fase==="copiando"?"Já foram "+H(j.feito)+" de "+H(j.total)+".":j.fase==="preparando"?"A cópia ainda está começando.":"A cópia terminou e está sendo conferida.");
async function pedirCancelar(){
 const j=E.job;if(!j||j.fase==="fim")return;
 const p=perguntar("Cancelar a descarga do "+j.rolo+"?",[jaForam(j),"Se cancelar, os arquivos prontos ficam nos HDs e dá para retomar depois. O cartão não pode ser formatado."],
  [["nao","Continuar a descarga"],["sim","Cancelar a descarga","perigo"]]);
 pgAberta.tipo="cancelar";
 if(await p==="sim")await api("/api/cancelar",{});
}
function desenharJob(){
 const j=E.job,box=$("job");
 if(pgAberta&&pgAberta.tipo==="cancelar"){if(!j||j.fase==="fim")pgAberta.fechar(null);else document.querySelector("#pgP p").textContent=jaForam(j)}
 const a=j?JSON.stringify([j.rolo,j.diaria,j.fase,j.status,j.msg,!!j.resultado]):"";
 if(a===assinJob){ if(j&&j.fase!=="fim"){const pct=j.total?100*j.feito/j.total:0;
   $("jbar").style.width=pct.toFixed(1)+"%";$("jpct").textContent=pct.toFixed(0)+"%";
   $("jnum").textContent=pct.toFixed(1)+"% · "+H(j.feito)+" de "+H(j.total)+" · "+H(j.velocidade)+"/s · falta "+D(j.eta)+" · "+j.arquivo;}
  if(j)$("jlog").textContent=(j.eventos||[]).join("\n");
  return}
 assinJob=a;$("jobsec").className="";
 if(!j){box.innerHTML="<p class=num>Nenhuma descarga rodando.</p>";return}
 box.innerHTML="";
 const rodando=j.fase!=="fim";
 box.append(el("div",{class:"fase"},j.rolo+" → "+j.diaria+(rodando?"  ·  "+j.fase:"")));
 box.append(el("div",{class:"num"},j.origem+"  →  "+j.destinos.length+" destino(s) · "+j.n_arquivos+" arquivos · "+H(j.bytes)));
 if(rodando){
  const pct=j.total?100*j.feito/j.total:0;
  box.append(el("div",{class:"pct",id:"jpct"},pct.toFixed(0)+"%"));
  box.append(el("div",{class:"barra"},el("i",{id:"jbar",style:"width:"+pct.toFixed(1)+"%"})));
  box.append(el("div",{class:"num",id:"jnum"},pct.toFixed(1)+"% · "+H(j.feito)+" de "+H(j.total)+" · "+H(j.velocidade)+"/s · falta "+D(j.eta)+" · "+j.arquivo));
  box.append(el("div",{class:"acoes"},el("button",{class:"perigo",onclick:pedirCancelar},"Cancelar…")));
 }else{
  const R=j.resultado||{};
  const cls=R.pode_formatar?"ok":(j.status==="ok"?"av":"er");
  const tit=R.pode_formatar?"PODE FORMATAR":(j.status==="ok"?"CONFERIDO · NÃO FORMATE AINDA":(j.status==="cancelado"?"CANCELADO · NÃO FORMATE":"NÃO FORMATE"));
  $("jobsec").className=cls;
  box.append(el("div",{class:"banner "+cls},tit,el("small",{},j.msg)));
  if(R.clipes_com_alerta)box.append(el("p",{class:"aviso"},R.clipes_com_alerta+" clipe(s) fora da especificação do projeto: veja o relatório."));
  for(const e of (R.erros||[]))box.append(el("div",{class:"erro num"},e.arquivo+" → "+Object.entries(e.destinos).map(([k,v])=>k.split("/").slice(-2,-1)+": "+v).join(" · ")));
  const ac=el("div",{class:"acoes"});
  if(R.relatorio&&j.status!=="cancelado"&&!R.interrompido)ac.append(el("button",{class:"sec",onclick:()=>api("/api/abrir",{caminho:R.relatorio}).then(r=>r.erro&&alert(r.erro))},"Abrir relatório"));
  if(R.pode_formatar&&j.origem.startsWith("/Volumes/"))ac.append(el("button",{class:"sec",onclick:async()=>{const r=await api("/api/ejetar",{});alert(r.erro||"Cartão ejetado.")}},"Ejetar cartão"));
  ac.append(el("button",{onclick:async()=>{await api("/api/limpar",{});origem=null;dataMexida=false;confirmou="";atualizar();planejar()}},"Próximo cartão"));
  box.append(ac);
 }
 box.append(el("pre",{id:"jlog"},(j.eventos||[]).join("\n")));
}
const diasAbertos={};
function situacaoDia(cs){
 const ruins=cs.filter(h=>h.status!=="ok").length,poucas=cs.filter(h=>h.status==="ok"&&!h.pode_formatar).length;
 if(ruins)return["erro",ruins+(ruins>1?" cartões":" cartão")+": não formate"];
 if(poucas)return["aviso",poucas+(poucas>1?" cartões":" cartão")+" com poucas cópias"];
 return["ok",cs.length>1?"Todos: pode formatar":"Pode formatar"];
}
function desenharHist(){
 const a=JSON.stringify(E.historico);if(a===assinHist)return;assinHist=a;
 const box=$("hist"),foco=document.activeElement&&document.activeElement.dataset?document.activeElement.dataset.dia:null;box.innerHTML="";
 if(!E.historico.length){box.append(el("p",{class:"num"},"Nada ainda nos destinos marcados."));return}
 const grupos={};for(const h of E.historico)(grupos[h.diaria]=grupos[h.diaria]||[]).push(h);
 const dias=Object.keys(grupos).sort((x,y)=>y.localeCompare(x,"pt",{numeric:true}));
 dias.forEach((d,i)=>{
  const cs=grupos[d].slice().sort((x,y)=>(x.pode_formatar?1:0)-(y.pode_formatar?1:0)),[cls,tx]=situacaoDia(cs);
  const t=el("table",{},el("tr",{},...["Rolo","Fonte","Cartão","Arquivos","Tamanho","Duração","Fim","Cópias","Situação"].map((x,k)=>el("th",k>2&&k<8&&k!==6?{style:"text-align:right"}:{},x))));
  for(const h of cs){
   const s=h.pode_formatar?el("span",{class:"ok"},"pode formatar"):el("span",{class:h.status==="ok"?"aviso":"erro"},h.status==="ok"?"poucas cópias":"não formate: "+(h.interrompido?"parou no meio":h.status));
   t.append(el("tr",{},el("td",{},el("b",{},h.rolo)),el("td",{},h.fonte_nome),el("td",{},h.volume),el("td",{class:"n"},h.arquivos),el("td",{class:"n"},H(h.bytes)),el("td",{class:"n"},D(h.duracao)),el("td",{},h.fim.slice(5,16)),el("td",{class:"n"},h.copias_boas),el("td",{class:"sit"},s)));
  }
  const tab=el("div",{class:"tab"},t),seta=el("span",{class:"seta","aria-hidden":"true"});
  const b=el("button",{"data-dia":d},seta,el("b",{},rotDia(d)),el("span",{},cs.length+(cs.length>1?" cartões":" cartão")),el("span",{},H(cs.reduce((n,h)=>n+(h.bytes||0),0))),el("span",{class:"sit "+cls},tx));
  const abre=v=>{tab.hidden=!v;seta.textContent=v?"▾":"▸";b.setAttribute("aria-expanded",v)};
  abre(d in diasAbertos?diasAbertos[d]:i===0);
  b.onclick=()=>{diasAbertos[d]=tab.hidden;abre(tab.hidden)};
  box.append(el("div",{class:"dia"},b,tab));if(foco===d)b.focus();
 });
}

// ───── relatório da diária para a equipe ─────
let assinDias="",assinHistD="",dAtual="",dPdfs=[],dSujo=false;
const rotDia=d=>{const m=/^(D\d+)_(\d\d)(\d\d)(\d\d)$/.exec(d);return m?m[1]+" · "+m[4]+"/"+m[3]+"/20"+m[2]:d};
function desenharDiarias(){
 const ds=E.diarias||[],a=JSON.stringify(ds),h=JSON.stringify(E.historico);
 $("secDiaria").hidden=!ds.length;if(!ds.length){assinDias=a;return}
 if(a!==assinDias){assinDias=a;const s=$("dSel");s.innerHTML="";for(const d of ds)s.append(el("option",{value:d},rotDia(d)));
  s.value=ds.includes(dAtual)?dAtual:ds[0]}
 if($("dSel").value!==dAtual||(h!==assinHistD&&!dSujo)){assinHistD=h;carregarDiaria()}
}
async function diaria(rota,extra={}){
 const r=await api(rota,{diaria:dAtual,...extra});if(r.erro){alert(r.erro);return null}
 $("dTexto").textContent=r.texto;dPdfs=r.pdfs_existentes||[];$("dMostrar").disabled=!dPdfs.length;return r}
let dEqs=[];
const ORIGEM_EQ={manual:"trocada à mão",cartao:"da descarga",fonte:"da fonte"};
function desenharCartoes(cs,varias){
 const temEq=varias||(E.projeto.fontes||[]).some(f=>f.equipe),box=$("dCartoesL");$("dCartoes").hidden=!cs.length;box.innerHTML="";
 for(const c of cs){
  const i=el("input",{maxlength:"20",placeholder:"nenhuma",list:"dlEquipesC",style:"max-width:90px"});i.value=c.equipe;
  i.onchange=async()=>{const r=await diaria("/api/equipe_rolo",{rolo:c.rolo,equipe:i.value});if(r)carregarDiaria()};
  const vt=Object.entries(c.votos||{}).map(([q,n])=>n+" WAV na equipe "+q).join(" · ");
  const auto=c.origem==="manual"?el("button",{class:"sec",style:"padding:2px 8px;font-size:11px",onclick:async()=>{const r=await diaria("/api/equipe_rolo",{rolo:c.rolo,auto:true});if(r)carregarDiaria()}},"automático"):"";
  const nr=el("input",{maxlength:"6",style:"max-width:80px;font-weight:700",title:"Troque aqui o número do cartão: muda a pasta, o índice e os relatórios nos dois HDs"});nr.value=c.rolo;
  nr.onchange=async()=>{const n=nr.value.trim().toUpperCase();if(n===c.rolo||!n){nr.value=c.rolo;return}
   const s=await api("/api/renumerar",{rolo:c.rolo,novo:n,simular:true});if(s.erro){alert(s.erro);nr.value=c.rolo;return}
   if(await perguntar("Trocar "+c.rolo+" por "+n+"?",["Em "+s.plano.map(x=>x.hd).join(" e ")+": muda o nome da pasta, o índice e os relatórios. A mídia não é tocada.","Se a diária já está no Resolve, os clipes deste cartão vão precisar ser religados."],
    [["nao","Deixar "+c.rolo],["sim","Trocar para "+n,"perigo"]])!=="sim"){nr.value=c.rolo;return}
   nr.disabled=true;const r=await api("/api/renumerar",{rolo:c.rolo,novo:n});if(r.erro)alert(r.erro);carregarDiaria();atualizar()};
  if(!temEq){i.hidden=true}
  box.append(el("div",{class:"lin",style:"align-items:center;margin-top:4px"},nr,
   el("span",{class:"num",style:"flex:2"},c.fonte),i,el("span",{class:"num",style:"flex:1.4"},ORIGEM_EQ[c.origem]+(vt?" ("+vt+")":"")),
   el("span",{style:"max-width:100px"},auto),
   el("button",{class:"sec",style:"flex:0 0 auto","aria-label":"Consertar o "+c.rolo,onclick:()=>consertar(c.rolo)},"Consertar…")))}
}
// ───── consertos de um cartão já descarregado ─────
async function consertar(rolo){
 const v=await perguntar("Consertar o "+rolo,["A mídia não é apagada nem alterada em nenhuma destas opções."],
  [["conferir","Conferir de novo","","Relê o cartão nos HDs marcados e compara com o que foi lido na descarga. Se tudo bater, um cartão com erro pode voltar a PODE FORMATAR."],
   ["diaria","Mudar de diária…","sec","Para cartão que entrou com a data ou o número da diária errado."],
   ["retirar","Arquivos retirados de propósito…","sec","Marca o que você apagou dos HDs por querer, para sair dos relatórios."],["nao","Voltar","sec"]]);
 if(v==="conferir")conferir(rolo);else if(v==="diaria")mudarDiaria(rolo);else if(v==="retirar")retirar(rolo);
}
async function conferir(rolo,dia=dAtual){
 const r=await api("/api/conferir",{diaria:dia,rolo});if(r.erro)return avisar("er","Não comecei a conferir",r.erro);
 $("avisos").innerHTML="";atualizar();
}
function mudarDiaria(rolo){
 const m=/^D(\d+)_(\d\d)(\d\d)(\d\d)$/.exec(dAtual),dia=dAtual;
 const n=el("input",{type:"number",min:"1",max:"999",required:""}),d=el("input",{type:"date",required:""}),td=el("input",{type:"checkbox",style:"width:auto"});
 n.value=+m[1];d.value="20"+m[2]+"-"+m[3]+"-"+m[4];
 const para=()=>"D"+n.value.padStart(2,"0")+"_"+d.value.slice(2).replaceAll("-","");
 formulario("Mudar o "+rolo+" de diária",[el("div",{class:"lin"},campo("Diária nº",n),campo("Data",d)),el("label",{class:"chk"},td,"Levar todos os cartões da "+rotDia(dia)),
  el("p",{class:"ajuda"},"Muda a pasta, o índice e os relatórios em todos os HDs marcados. Os frames com burn-in deste cartão têm a data antiga gravada: vão para a cópia de segurança, e é preciso gerar de novo. Se a diária já está no Resolve, os clipes vão precisar ser religados.")],"Mudar",async()=>{
  const r=await api("/api/mudar_diaria",{diaria:dia,rolo,todos:td.checked,para:para()});if(r.erro)return r.erro;
  dAtual=para();avisar(r.avisos.length?"av":"ok",(td.checked?"Cartões na ":rolo+" na ")+rotDia(dAtual),"A cópia do que havia antes está em "+r.copia+", em cada HD.",r.avisos);
  await atualizar()});
}
async function retirar(rolo){
 const dia=dAtual,r=await api("/api/arquivos",{diaria:dia,rolo});if(r.erro)return avisar("er","Não li os arquivos do "+rolo,r.erro);
 const motivo=el("input",{maxlength:"120",placeholder:"ex.: repetidos da D04"});
 const cbs=r.arquivos.map(a=>{const cb=el("input",{type:"checkbox",value:a.arquivo,style:"width:auto"});cb.checked=!!a.retirado;return cb});
 const faltam=r.arquivos.map((a,i)=>a.falta.length?i:-1).filter(i=>i>=0);
 const lista=el("div",{style:"max-height:300px;overflow:auto;margin:8px 0"},...r.arquivos.map((a,i)=>el("label",{class:"chk"},cbs[i],el("span",{style:"overflow-wrap:anywhere"},a.arquivo),
  el("span",{class:"tm"},a.retirado?"retirado: "+a.retirado:a.falta.length?"falta em "+a.falta.join(" e "):a.repetido?"repetido do "+a.repetido:H(a.bytes)))));
 formulario("Arquivos do "+rolo+" retirados de propósito",[
  el("p",{class:"ajuda"},faltam.length?faltam.length+" arquivo(s) não estão em algum dos HDs marcados.":"Todos os arquivos estão nos HDs marcados."),
  faltam.length?el("button",{type:"button",class:"sec",onclick:()=>faltam.forEach(i=>cbs[i].checked=true)},"Marcar os que faltam"):null,lista,campo("Motivo",motivo)].filter(Boolean),"Salvar",async()=>{
  const s=await api("/api/retirar",{diaria:dia,rolo,arquivos:cbs.filter(x=>x.checked).map(x=>x.value),motivo:motivo.value});if(s.erro)return s.erro;
  avisar("ok",rolo+": "+s.n+" arquivo(s) fora da conta","Os relatórios da diária foram refeitos. Gere de novo a folha de frames se ela já tinha saído.");carregarDiaria();atualizar()});
}
let cVisto=null;
function desenharConf(){
 const j=E.conf_job,roda=!!j&&j.fase!=="fim";
 if(cVisto===null)cVisto=j&&!roda?j.inicio:0;
 $("cProg").hidden=!roda;$("confTudo").disabled=roda;
 if(roda){const p=j.t?100*j.k/j.t:0;$("cMsg").textContent="Conferindo de novo: "+j.msg;$("cConta").textContent=j.t?p.toFixed(0)+"% · "+H(j.k)+" de "+H(j.t):"";$("cBar").style.width=p.toFixed(1)+"%";return}
 if(!j||cVisto===j.inicio)return;cVisto=j.inicio;
 if(j.erro)return avisar("er","A conferência parou",j.erro);
 const ruins=j.cartoes.filter(c=>!c.ok),lista=[];
 for(const c of j.cartoes.length>12?ruins:j.cartoes){lista.push(c.rolo+" ("+c.diaria.split("_")[0]+"): "+c.msg);for(const x of c.problemas.slice(0,10))lista.push("    "+x.arquivo+" no "+x.hd+": "+x.erro)}
 avisar(ruins.length?"er":"ok",ruins.length?ruins.length+(ruins.length>1?" cartões":" cartão")+" com problema":"Tudo confere",j.cartoes.length+(j.cartoes.length>1?" cartões relidos":" cartão relido")+" nos HDs marcados.",lista);
}
async function carregarDiaria(){dAtual=$("dSel").value;const r=await diaria("/api/diaria");
 if(!r)return;$("dLoc").value=r.info.locacao||"";$("dEq").value=r.info.equipe||"";$("dNota").value=r.info.nota||"";
 dEqs=r.equipes||[];const varias=dEqs.length>1,box=$("dEquipes");box.innerHTML="";$("dGeral").hidden=varias;
 desenharCartoes(r.cartoes||[],varias);
 if(varias)for(const q of dEqs){const qi=(r.info.equipes||{})[q]||{};   // locação e nota de cada equipe
  const l=el("input",{class:"dqLoc",placeholder:"ex.: Mercado central"});l.value=qi.locacao||"";l.dataset.eq=q;l.oninput=()=>{dSujo=true};
  const n=el("input",{class:"dqNota",placeholder:"o que esta equipe precisa saber do dia"});n.value=qi.nota||"";n.dataset.eq=q;n.oninput=()=>{dSujo=true};
  box.append(el("div",{class:"lin",style:"margin-top:8px"},el("div",{style:"max-width:110px;padding-top:24px"},el("b",{},q?"Equipe "+q:"Sem equipe")),
   el("div",{style:"max-width:320px"},el("label",{class:"f"},"Locação"),l),el("div",{},el("label",{class:"f"},"Nota da equipe"),n)))}
 dSujo=false}
const camposDiaria=()=>{const eqs={};for(const q of dEqs)eqs[q]={locacao:"",nota:""};
 for(const x of document.querySelectorAll(".dqLoc"))eqs[x.dataset.eq].locacao=x.value;
 for(const x of document.querySelectorAll(".dqNota"))eqs[x.dataset.eq].nota=x.value;
 return {locacao:$("dLoc").value,equipe:$("dEq").value,nota:$("dNota").value,...(dEqs.length>1?{equipes:eqs}:{})}};
async function salvarDiaria(){if(!dSujo)return true;const r=await diaria("/api/salvar_diaria",camposDiaria());if(r)dSujo=false;return !!r}
async function copiar(t){const h=window.webkit&&window.webkit.messageHandlers&&window.webkit.messageHandlers.descarga;
 if(h){h.postMessage({copiar:t});return}
 try{await navigator.clipboard.writeText(t)}catch(e){const x=el("textarea");x.value=t;document.body.append(x);x.select();document.execCommand("copy");x.remove()}}
function avisoBotao(b,txt){const v=b.textContent;b.textContent=txt;setTimeout(()=>b.textContent=v,1600)}

// ───── projeto: editar, abrir, criar ─────
const FPS=[["","qualquer"],["24000/1001","23,976"],["24/1","24"],["25/1","25"],["30000/1001","29,97"],["30/1","30"],["48/1","48"],["50/1","50"],["60000/1001","59,94"],["60/1","60"]];
const RES=[["","qualquer"],["1920x1080","1920x1080 (HD)"],["2048x1080","2048x1080 (2K DCI)"],["3840x2160","3840x2160 (UHD)"],["4096x2160","4096x2160 (4K DCI)"],["outra","outra…"]];
const PIX=[["","qualquer"],["yuv422p10le","4:2:2 10 bits"],["yuv420p10le","4:2:0 10 bits"],["yuv422p","4:2:2 8 bits"],["yuv420p","4:2:0 8 bits"]];
const TAXA=[["","qualquer"],["44100","44,1 kHz"],["48000","48 kHz"],["96000","96 kHz"]];
const FMT=[["","qualquer"],["16","16 bits"],["24","24 bits"],["32f","32 bits float"]];
const JAN=[["","quadro inteiro"],["1.7778","16:9 (1,78)"],["1.85","1,85"],["2","2:1"],["2.39","2,39 (scope)"]];
const TIPOS=[["camera","câmera"],["som","som"],["outro","outro"]];
const MODELOS=["Sony FX3","Sony FX30","Sony FX6","Sony FX9","Sony A7S III","Sony Venice","Sony Burano","Canon C70","Canon C300 III","Canon R5 C","Blackmagic Pocket 6K","Blackmagic URSA","RED Komodo","ARRI Alexa Mini","DJI drone","GoPro","iPhone","Zoom F8n Pro","Zoom F6","MixPre-6","Sound Devices 833","Sound Devices 888","Tascam","Zoom H6","Fotos de cena","Celular"];
let R=null,origIds=new Set(),pastaProjAuto=false;
const FUNCOES={
 "Direção":["Direção","Codireção","1ª assistência de direção","2ª assistência de direção","3ª assistência de direção","Continuidade","Preparação de elenco","Direção de segunda unidade"],
 "Roteiro e pesquisa":["Roteiro","Argumento","Pesquisa","Pesquisa de imagens","Entrevistas","Consultoria"],
 "Produção":["Produção","Produção executiva","Coprodução","Produção associada","Direção de produção","Coordenação de produção","Produção de set","Produção local","Produção de locação","Produção de elenco","Assistência de produção","Platô","Administração","Controladoria","Assessoria jurídica"],
 "Fotografia":["Direção de fotografia","Operação de câmera","Câmera","Segunda câmera","1ª assistência de câmera (foco)","2ª assistência de câmera","Assistente de câmera","Operação de Steadicam / gimbal","Operação de drone","Video assist","Fotografia still","Making of"],
 "Material e dados":["Logger","DIT","Data manager","Data wrangler"],
 "Elétrica e maquinária":["Gaffer","Eletricista","Assistência de elétrica","Maquinista-chefe","Maquinista","Assistência de maquinária","Gerador"],
 "Som":["Som direto","Técnico de som","Microfonista","Assistência de som","Desenho de som","Edição de som","Edição de diálogos","Foley","Mixagem","Estúdio de som"],
 "Arte":["Direção de arte","Cenografia","Produção de arte","Assistência de arte","Produção de objetos","Contrarregra","Cenotécnica","Efeitos especiais"],
 "Figurino e caracterização":["Figurino","Assistência de figurino","Camareira / camareiro","Maquiagem","Cabelo","Caracterização"],
 "Elenco e participação":["Elenco","Personagem","Participação","Narração","Figuração","Dublê"],
 "Música":["Trilha sonora original","Direção musical","Supervisão musical","Músicos"],
 "Montagem e finalização":["Montagem","Edição","Assistência de montagem","Coordenação de pós-produção","Supervisão de pós-produção","Correção de cor","Conformação","Efeitos visuais","Motion design","Design gráfico e créditos","Legendagem","Audiodescrição","Libras","Masterização / DCP"],
 "Logística e apoio":["Transporte","Motorista","Alimentação","Segurança","Saúde no set","Guia / mediação local","Tradução"],
 "Lançamento":["Distribuição","Assessoria de imprensa","Comunicação","Redes sociais","Cartaz e identidade visual","Acessibilidade","Produção de impacto"]};
function secFicha(){
 if(!R.ficha||!R.ficha.length)R.ficha=["Direção","Direção de fotografia","Som direto","Logger"].map(f=>({funcao:f,nome:""}));
 const lista=el("div",{});
 const desenha=()=>{lista.innerHTML="";R.ficha.forEach((x,i)=>lista.append(el("div",{class:"gficha"},
  inp(x.funcao,v=>x.funcao=v,{list:"dlFuncoes",placeholder:"função"}),inp(x.nome,v=>x.nome=v,{placeholder:"nome"}),
  el("button",{class:"sec",title:"Tirar esta linha",onclick:()=>{R.ficha.splice(i,1);desenha()}},"×"))))};
 desenha();
 const mais=f=>{R.ficha.push({funcao:f,nome:""});desenha();lista.lastChild.querySelectorAll("input")[f?1:0].focus()};
 const add=el("select",{style:"max-width:320px","aria-label":"Adicionar função"},el("option",{value:""},"+ Adicionar função…"));
 for(const g in FUNCOES)add.append(el("optgroup",{label:g},...FUNCOES[g].map(f=>el("option",{value:f},f))));
 add.onchange=()=>{const f=add.value;add.value="";if(f)mais(f)};
 return el("section",{},el("h2",{},"Ficha da produção"),
  el("p",{class:"ajuda"},"Vai no cabeçalho dos relatórios da diária; logger e DIT também assinam o ASC MHL. Linha sem nome não é salva."),
  el("datalist",{id:"dlFuncoes"},...Object.values(FUNCOES).flat().map(f=>el("option",{value:f}))),lista,
  el("div",{class:"acoes"},add,el("button",{class:"sec",onclick:()=>mais("")},"+ Outra função")));
}
const nomeP=s=>String(s||"").normalize("NFD").replace(/[̀-ͯ]/g,"").toUpperCase().replace(/[^A-Z0-9_-]+/g,"_").replace(/_+/g,"_").replace(/^[_-]+|[_-]+$/g,"");
function inp(val,on,a={}){const i=el("input",a);i.value=val==null?"":val;i.oninput=()=>on(i.value,i);return i}
function sel(ops,val,on,a={}){const s=el("select",a);for(const [v,t] of ops)s.append(el("option",{value:v},t));s.value=val==null?"":String(val);if(s.selectedIndex<0)s.value="";s.onchange=()=>on(s.value,s);return s}
function campo(rot,x){return el("div",{},el("label",{class:"f"},rot),x)}
function travada(f){return origIds.has(f.id)&&(E.usados||[]).includes(f.id)}
function pastaAuto(f){
 const m=nomeP(String(f.nome||"").replace(/^(cam|câmera|camera)\s+[a-z]{1,2}\b\s*[·:\-]?\s*/i,"").replace(/^(som|som direto)\b\s*[·:\-]?\s*/i,"").replace(/^(sony|canon|blackmagic|arri|red|dji|sound devices|zoom|panasonic|nikon)\s+/i,""));
 if(f.tipo==="camera")return "01_CAMERAS/CAM_"+f.rolo+(m?"_"+m:"");
 if(f.tipo==="som")return (R?R.fontes:[...E.projeto.fontes,f]).filter(x=>x.tipo==="som").length>1?"02_SOM-DIRETO/SOM_"+f.rolo+(m&&m!=="DIRETO"?"_"+m:""):"02_SOM-DIRETO";
 return "03_OUTROS/"+(m||f.rolo);
}
function prefLivre(tipo){const usa=new Set((R||E.projeto).fontes.map(f=>f.rolo));
 const c=tipo==="camera"?"ABCDEGHJKLMNPQRTUVWXYZ".split(""):tipo==="som"?["SD","SA","SB","SC","SE","SF","SG"]:["F","FT","CL","OU","X","Y"];return c.find(x=>!usa.has(x))||""}
function fmtAudio(a){return a.codec==="pcm_f32le"?"32f":(a.bits?String(a.bits):"")}
function abrirEditor(){
 if(!E)return;if(E.job&&E.job.fase!=="fim"){alert("Espere a descarga terminar para mexer no projeto.");return}
 R=JSON.parse(JSON.stringify(E.projeto));R.especificacao=R.especificacao||{};R.especificacao.video=R.especificacao.video||{};
 R.especificacao.audio=R.especificacao.audio||{};R.miniaturas=R.miniaturas||{largura:480};R.equipes=R.equipes||[];
 for(const f of R.fontes)f.curva=f.curva||"";
 origIds=new Set(R.fontes.map(f=>f.id));pastaProjAuto=R.pasta===nomeP(R.projeto)&&!(E.usados||[]).length;
 document.querySelector("main").hidden=true;$("editor").hidden=false;desenharEditor();window.scrollTo(0,0);
}
function secAviso(){
 const s=el("section",{},el("h2",{},"Aviso no celular")),corpo=el("div",{});s.append(corpo);
 const pedir=async(b,bt)=>{bt.disabled=true;const r=await api("/api/aviso",b);bt.disabled=false;if(r.erro){alert(r.erro);return null}if("aviso" in r)E.aviso=r.aviso;return r};
 const desenha=()=>{corpo.innerHTML="";const c=(E.aviso||{}).canal;
  corpo.append(el("p",{class:"ajuda"},"Quando a descarga termina, ou dá problema, chega um aviso no celular pelo app gratuito ntfy. Vai só o número do cartão, o tamanho e o resultado. Precisa de internet no Mac e vale para todos os projetos deste Mac."));
  if(!c){const b=el("button",{onclick:async()=>{if(await pedir({ligar:true},b))desenha()}},"Ligar o aviso");corpo.append(el("div",{class:"acoes"},b));return}
  const bc=el("button",{class:"sec",onclick:()=>{copiar(c);avisoBotao(bc,"Copiado")}},"Copiar o canal");
  const bt=el("button",{onclick:async()=>{if(await pedir({testar:true},bt))avisoBotao(bt,"Enviado: veja o celular")}},"Mandar um teste");
  const bd=el("button",{class:"sec",onclick:async()=>{if(await pedir({ligar:false},bd))desenha()}},"Desligar");
  corpo.append(el("p",{},"1. Instale o app ntfy no celular (App Store ou Google Play). 2. Toque em + e assine este canal: ",el("b",{style:"user-select:text;font-size:20px"},c)),
   el("p",{class:"ajuda"},"Quem mais precisar do aviso assina o mesmo canal. Trate como senha: quem tem o canal lê os avisos."),el("div",{class:"acoes"},bt,bc,bd))};
 desenha();return s;
}
function fecharEditor(){R=null;$("editor").hidden=true;$("editor").innerHTML="";document.querySelector("main").hidden=false}
function desenharEditor(){
 const box=$("editor"),V=R.especificacao.video,A=R.especificacao.audio;box.innerHTML="";
 const outros=(E.recentes||[]).filter(x=>x!==E.projeto_caminho);
 box.append(el("section",{},el("h2",{},"Projeto aberto"),el("div",{class:"num"},E.projeto_caminho),
  el("div",{class:"acoes"},el("button",{class:"sec",onclick:()=>escolher("abrir")},"Abrir outro projeto…"),el("button",{class:"sec",onclick:()=>escolher("novo")},"Criar projeto novo…")),
  outros.length?el("div",{style:"margin-top:12px"},el("label",{class:"f"},"Recentes"),el("div",{class:"vols"},...outros.map(x=>el("div",{class:"vol",onclick:()=>projetoAbrir(x)},el("span",{class:"nm"},x.split("/").slice(-2,-1)[0]),el("span",{class:"tm",style:"min-width:0"},x))))):null));
 const pastaI=inp(R.pasta,v=>{R.pasta=v;pastaProjAuto=false});
 box.append(el("section",{},el("h2",{},"Dados do projeto"),
  el("div",{class:"lin"},campo("Nome do projeto",inp(R.projeto,v=>{R.projeto=v;if(pastaProjAuto){R.pasta=nomeP(v);pastaI.value=R.pasta}})),
   campo("Produtora",inp(R.producao,v=>R.producao=v)),campo("Pasta do projeto nos HDs",pastaI)),
  el("div",{class:"lin"},campo("Cópias para liberar o cartão",sel([["1","1"],["2","2"],["3","3"],["4","4"]],R.copias_minimas,v=>R.copias_minimas=+v)),
   campo("Conferência",sel([["xxh64","XXH64 (o mais rápido)"+(E.xxh64?"":" · indisponível nesta máquina")],["md5","MD5 (padrão)"],["sha1","SHA-1"],["sha256","SHA-256"],["sha512","SHA-512"]],R.hash||"md5",v=>R.hash=v)),
   campo("Janela do frame no relatório",sel(JAN,R.miniaturas.janela==null?"":String(R.miniaturas.janela),v=>R.miniaturas.janela=v?+v:null)),
   campo("Virada da diária",sel([["0","meia-noite"],["3","3h"],["4","4h"],["5","5h"],["6","6h (padrão)"],["7","7h"],["8","8h"],["10","10h"],["12","meio-dia"]],String(R.virada==null?6:R.virada),v=>R.virada=+v)))));
 const res=V.largura?V.largura+"x"+V.altura:"",resConhecida=RES.some(x=>x[0]===res);
 const outra=el("div",{class:"lin",style:"max-width:340px"+(res&&!resConhecida?"":";display:none")},
  campo("Largura",inp(V.largura,v=>V.largura=v,{type:"number"})),campo("Altura",inp(V.altura,v=>V.altura=v,{type:"number"})));
 const chkO=el("input",{type:"checkbox",style:"width:20px;height:20px"});chkO.checked=!!R.conferir_origem;chkO.onchange=()=>R.conferir_origem=chkO.checked;
 box.lastChild.append(el("label",{class:"chk",style:"margin-top:12px;max-width:900px"},chkO,el("span",{},"Conferir também o cartão: relê a origem depois de copiar e compara com o hash da cópia (pega leitor, cabo ou cartão instável; roda junto com a conferência dos HDs)")));
 const chk=el("input",{type:"checkbox",style:"width:20px;height:20px"});chk.checked=!!V.audio_obrigatorio;chk.onchange=()=>V.audio_obrigatorio=chk.checked;
 box.append(secFicha());
 box.append(el("section",{},el("h2",{},"O que conferir em cada clipe"),
  el("p",{class:"ajuda"},"O app avisa (não bloqueia) quando um clipe vem diferente. Deixe em \"qualquer\" o que não importa."),
  el("div",{class:"lin"},campo("Câmera · fps",sel(FPS,V.fps,v=>{if(v)V.fps=v;else delete V.fps})),
   campo("Câmera · resolução",sel(RES,res&&!resConhecida?"outra":res,v=>{if(v==="outra"){outra.style.display=""}else{outra.style.display="none";if(v){const [w,h]=v.split("x");V.largura=+w;V.altura=+h}else{delete V.largura;delete V.altura}}})),
   campo("Câmera · cor",sel(PIX,V.pix_fmt,v=>{if(v)V.pix_fmt=v;else delete V.pix_fmt}))),
  outra,
  el("label",{class:"chk",style:"margin-top:12px;max-width:520px"},chk,"Avisar quando a câmera gravar sem áudio (guia para o sync)"),
  el("div",{class:"lin",style:"max-width:700px"},campo("Som · taxa",sel(TAXA,A.taxa,v=>{if(v)A.taxa=+v;else delete A.taxa})),
   campo("Som · formato",sel(FMT,fmtAudio(A),v=>{delete A.bits;delete A.codec;if(v==="32f"){A.bits=32;A.codec="pcm_f32le"}else if(v){A.bits=+v}})))));
 const fs=el("section",{},el("h2",{},"Fontes (câmeras, gravadores de som e outros)"),
  el("p",{class:"ajuda"},"O prefixo vira o nome do rolo (A → A001, A002…). Câmeras Sony com nome Cam ID + Reel# usam o reel do cartão. Fontes que já têm rolos descarregados ficam com prefixo e pasta travados. Equipe (1, 2…): com duas equipes gravando ao mesmo tempo, cada uma ganha a sua timeline no Resolve e o seu bloco nos relatórios; deixe em branco a fonte que anda com uma ou com a outra e escolha no cartão."),
  el("div",{class:"gf cab",style:"margin-top:14px"},el("span",{},"Tipo"),el("span",{},"Nome"),el("span",{},"Prefixo"),el("span",{},"Equipe"),el("span",{},"Pasta dentro da diária"),el("span",{},"Curva do frame"),el("span",{},"")));
 const dl=el("datalist",{id:"modelos"});for(const m of MODELOS)dl.append(el("option",{value:m}));fs.append(dl);
 fs.append(el("datalist",{id:"dlEquipes"},...["1","2","3"].map(x=>el("option",{value:x}))));
 const curvas=[["","nenhuma"],["slog3","S-Log3 → 709 (Sony)"],["clog2","Canon Log 2 → 709 (Canon)"],...(E.luts||[]).map(l=>[l,"LUT "+l])];
 const grupos={};for(const l of E.luts_resolve||[])if(!(E.luts||[]).includes(l.nome+".cube"))(grupos[l.marca]=grupos[l.marca]||[]).push(l);
 const comLuts=(s,v)=>{for(const m in grupos)s.append(el("optgroup",{label:"DaVinci · "+m},...grupos[m].map(l=>el("option",{value:l.id},l.nome+(/LC-709TypeA$/.test(l.nome)?" (altas-luzes mais suaves)":"")))));s.value=v||"";return s};
 R.fontes.forEach((f,i)=>{
  const tr=travada(f),opsC=curvas.some(c=>c[0]===f.curva)||String(f.curva).startsWith("resolve:")?curvas:curvas.concat([[f.curva,"LUT "+f.curva]]);
  const pI=inp(f.pasta,v=>{f.pasta=v;f._auto=false});pI.disabled=tr;
  const cS=comLuts(sel(opsC,f.curva,v=>f.curva=v),f.curva);
  const refaz=()=>{if(f._auto){f.pasta=pastaAuto(f);pI.value=f.pasta}};
  const nI=inp(f.nome,v=>{f.nome=v;if(f._auto&&f.tipo==="camera"&&!f.curva&&/sony|fx\d|a7s|venice|burano/i.test(v)){f.curva="slog3";cS.value="slog3"}if(f._auto&&f.tipo==="camera"&&!f.curva&&/canon|eos|\bc\d00/i.test(v)){f.curva="clog2";cS.value="clog2"}refaz()},{list:"modelos"});
  const xI=inp(f.rolo,(v,el_)=>{f.rolo=v.toUpperCase().replace(/[^A-Z]/g,"").slice(0,2);el_.value=f.rolo;refaz()},{maxlength:"2"});if(tr)xI.disabled=true;
  const mover=d=>{const j=i+d;if(j<0||j>=R.fontes.length)return;[R.fontes[i],R.fontes[j]]=[R.fontes[j],R.fontes[i]];desenharEditor()};
  const rm=el("button",{class:"perigo",title:tr?"já tem rolos descarregados":"tirar esta fonte",onclick:()=>{R.fontes.splice(i,1);desenharEditor()}},"✕");if(tr)rm.disabled=true;
  const eI=inp(f.equipe,v=>f.equipe=v.trim(),{maxlength:"20",placeholder:"—",list:"dlEquipes"});
  fs.append(el("div",{class:"gf"},sel(TIPOS,f.tipo,v=>{f.tipo=v;refaz();desenharEditor()}),nI,xI,eI,pI,cS,
   el("span",{class:"bt"},el("button",{class:"sec",title:"subir",onclick:()=>mover(-1)},"↑"),el("button",{class:"sec",title:"descer",onclick:()=>mover(1)},"↓"),rm,tr?el("span",{class:"trava"},"tem rolos"):null)));
 });
 const add=tipo=>{const p=prefLivre(tipo);const n=tipo==="camera"?"CAM "+p:tipo==="som"?"Som "+(R.fontes.filter(x=>x.tipo==="som").length+1):"Outro "+p;
  const f={id:"",nome:n,tipo,rolo:p,pasta:"",curva:"",_auto:true};R.fontes.push(f);
  for(const x of R.fontes)if(x._auto)x.pasta=pastaAuto(x);f.pasta=pastaAuto(f);desenharEditor()};
 fs.append(el("div",{class:"acoes"},el("button",{class:"sec",onclick:()=>add("camera")},"+ Câmera"),el("button",{class:"sec",onclick:()=>add("som")},"+ Som"),el("button",{class:"sec",onclick:()=>add("outro")},"+ Outro (fotos, celular, drone…)")));
 if((E.luts_resolve||[]).length)fs.append(el("p",{class:"ajuda"},"As LUTs \"DaVinci\" levam o log da câmera para Rec.709. A escolhida é copiada para a pasta do projeto ao salvar e vale para os próximos frames."));
 if(!(E.luts||[]).length)fs.append(el("p",{class:"ajuda"},"Para usar uma LUT de set no frame do relatório, ponha o arquivo .cube na pasta do projeto ("+E.projeto_caminho.split("/").slice(0,-1).join("/")+") e abra o editor de novo."));
 fs.append(el("div",{style:"max-width:520px;margin-top:14px"},campo("Outras equipes do projeto, separadas por vírgula",inp(R.equipes.join(", "),v=>R.equipes=v.split(",")))));
 box.append(fs);box.append(secAviso());
 box.append(el("section",{},el("div",{class:"acoes",style:"margin-top:0"},el("button",{onclick:()=>salvarProjeto(false)},"Salvar projeto"),el("button",{class:"sec",onclick:fecharEditor},"Cancelar")),
  el("p",{class:"ajuda"},"Salva em "+E.projeto_caminho+". A versão anterior fica ao lado, como projeto.json.anterior.")));
}
async function salvarProjeto(forcar){
 const P=JSON.parse(JSON.stringify(R));
 P.fontes=P.fontes.map(f=>({id:travada(f)?f.id:f.rolo,nome:f.nome,tipo:f.tipo,rolo:f.rolo,pasta:f.pasta,curva:f.curva||"",equipe:f.equipe||""}));
 const r=await api("/api/salvar_projeto",{projeto:P,forcar});
 if(r.erro&&r.erro.startsWith("CONFIRMAR:")){if(await perguntar("Salvar o projeto assim?",[r.erro.slice(10).trim()],[["nao","Voltar e corrigir"],["sim","Salvar mesmo assim","perigo"]])==="sim")return salvarProjeto(true);return}
 if(r.erro)return alert(r.erro);
 fecharEditor();projSig="";plano=null;await atualizar();planejar();
}
async function trocou(r,editar){
 if(r.erro)return alert(r.erro);
 origem=null;plano=null;tocou=false;assinatura="";projSig="";$("origemManual").value="";
 await atualizar();if(editar||R)abrirEditor();else planejar();
}
async function projetoAbrir(c){trocou(await api("/api/abrir_projeto",{caminho:c}),false)}
async function projetoNovo(c){trocou(await api("/api/novo_projeto",{caminho:c}),true)}
function escolher(modo){
 const h=window.webkit&&window.webkit.messageHandlers&&window.webkit.messageHandlers.descarga;
 if(h)return h.postMessage({escolher:modo});
 const c=prompt(modo==="novo"?"Pasta do projeto novo (ex.: /Users/eu/Projetos/MEU_DOC):":"Caminho do projeto.json (ou da pasta do projeto):");
 if(c)(modo==="novo"?projetoNovo:projetoAbrir)(c.trim());
}
// Câmera, som ou equipe que apareceu no meio do projeto: fica salva no projeto.json
function novaFonte(){
 const f={nome:"",tipo:"camera",rolo:prefLivre("camera"),curva:"",equipe:""};let pMexido=false,cMexida=false;
 const pI=inp(f.rolo,(v,i)=>{f.rolo=v.toUpperCase().replace(/[^A-Z]/g,"").slice(0,2);i.value=f.rolo;pMexido=true},{maxlength:"2"});
 const cS=sel([["","nenhuma"],["slog3","S-Log3 → 709 (Sony)"],["clog2","Canon Log 2 → 709 (Canon)"],...(E.luts||[]).map(l=>[l,"LUT "+l])],"",v=>{f.curva=v;cMexida=true});
 const cC=campo("Curva do frame no relatório",cS);
 const nI=inp("",v=>{f.nome=v;if(!cMexida&&f.tipo==="camera"){f.curva=/sony|fx\d|a7s|venice|burano/i.test(v)?"slog3":/canon|eos|\bc\d00/i.test(v)?"clog2":"";cS.value=f.curva}},{list:"modelosN",placeholder:"ex.: CAM D · Sony FX3",maxlength:"80"});
 const tS=sel(TIPOS,f.tipo,v=>{f.tipo=v;if(!pMexido){f.rolo=prefLivre(v);pI.value=f.rolo}cC.hidden=v!=="camera";if(v!=="camera"){f.curva="";cS.value=""}});
 const eI=inp("",v=>f.equipe=v.trim(),{maxlength:"20",placeholder:"nenhuma",list:"dlEquipesC"});
 formulario("Nova fonte no projeto",[el("div",{class:"lin"},campo("Tipo",tS),campo("Prefixo do rolo",pI)),campo("Nome",nI),
  el("datalist",{id:"modelosN"},...MODELOS.map(m=>el("option",{value:m}))),cC,campo("Equipe (escolha ou digite uma nova)",eI),
  el("p",{class:"ajuda"},"Fica salva no projeto e aparece nos próximos cartões.")],"Adicionar",async()=>{
  if(!f.nome.trim())return "Dê um nome para a fonte.";
  const r=await api("/api/nova_fonte",{fonte:{...f,pasta:pastaAuto(f)}});if(r.erro)return r.erro;
  await atualizar();$("fonte").value=r.id;equipeDaFonte();planejar()});
}
$("equipe").onchange=()=>{if($("equipe").value!=="+"){equipeAntes=$("equipe").value;return planejar()}$("equipe").value=equipeAntes;
 const i=el("input",{maxlength:"20",placeholder:"ex.: 3 ou Drone"});
 formulario("Nova equipe no projeto",[campo("Número ou nome",i),el("p",{class:"ajuda"},"Fica salva no projeto e aparece nos próximos cartões. Este cartão já vai com ela.")],"Adicionar",async()=>{
  const f=$("fonte").value,n=$("ncartao").value,r=await api("/api/nova_equipe",{equipe:i.value});if(r.erro)return r.erro;
  await atualizar();$("fonte").value=f;equipeDaFonte();$("ncartao").value=n;$("equipe").value=equipeAntes=r.equipe;planejar()})};
$("bNova").onclick=async()=>{
 const n=E.nova,r=await perguntar("Atualizar para a "+n.versao+"?",["Você está na "+E.versao+". O app baixa a versão nova do GitHub, confere e troca. A versão de agora fica guardada.","Evite atualizar no meio de uma diária."],
  [["nao","Agora não","sec"],["ver","Ver o que mudou","sec"],["sim","Atualizar"]]);
 if(r==="ver"){window.open(n.pagina);return}if(r!=="sim")return;
 const b=$("bNova");b.disabled=true;b.textContent="Atualizando…";
 const s=await api("/api/atualizar",{});b.disabled=false;
 if(s.erro)avisar("er","Não atualizou",s.erro,[],[["Abrir a página",()=>window.open(n.pagina)]]);else avisar("","Atualizado para a "+n.versao,"Feche e abra o Descarga para usar a versão nova.");
 atualizar()};
$("tema").value=tema();$("tema").onchange=()=>{localStorage.setItem("tema",$("tema").value);porTema();if(E)nativo()};
$("bProj").onclick=()=>R?fecharEditor():abrirEditor();
$("go").onclick=()=>iniciar();
$("dSel").onchange=async()=>{const nova=$("dSel").value;
 if(dSujo){$("dSel").value=dAtual;
  const r=await perguntar("Os dados da "+rotDia(dAtual)+" não foram salvos",["Locação, equipe ou nota mudaram desde a última vez que você salvou."],
   [["salvar","Salvar e trocar"],["nao","Ficar nesta diária","sec"],["perder","Trocar sem salvar","perigo"]]);
  if(r!=="salvar"&&r!=="perder")return;
  if(r==="salvar"&&!await salvarDiaria())return;
  dSujo=false;$("dSel").value=nova}
 carregarDiaria();resolveInfo()};
// ───── DaVinci Resolve ─────
let rInfo=null,rDiaria="",rVisto="";
async function resolveInfo(){rDiaria=dAtual;const r=await api("/api/resolve_info",{diaria:dAtual});rInfo=r;
 $("rStatus").textContent=r.aberto?"Resolve "+r.versao+" · aberto: "+(r.projeto||"nenhum projeto"):"Resolve fechado ou sem acesso";
 $("rStatus").title=r.erro||"";$("rProj").placeholder=r.projeto?r.projeto+" (o aberto)":"o projeto aberto";
 const s=$("rRolo"),v=s.value;s.innerHTML="";for(const x of (r.rolos||[]))s.append(el("option",{value:x},x));if((r.rolos||[]).includes(v))s.value=v}
function desenharResolve(){const ds=E.diarias||[];$("secResolve").hidden=!ds.length;if(!ds.length)return;
 if(dAtual&&rDiaria!==dAtual)resolveInfo();
 const j=E.resolve_job,b=$("rMontar");
 if(j&&j.fase!=="fim"){b.disabled=true;$("rMostrar").hidden=true;b.textContent=j.programa==="premiere"?"Gerando o XML…":"Mandando para o Resolve…";$("rLog").textContent=j.msg+(j.t?" · "+j.k+" de "+j.t:"");return}
 b.disabled=false;rotuloResolve();
 if(j&&j.fase==="fim"&&rVisto!==j.inicio){rVisto=j.inicio;$("rLog").textContent=j.erro?"⚠️ "+j.erro:j.texto;$("rMostrar").hidden=!(j.arquivos||[]).length;resolveInfo()}}
$("rEscopo").onchange=()=>{$("rRoloBox").hidden=$("rEscopo").value!=="cartao"};
const paraPremiere=()=>$("rProg").value==="premiere";
const rotuloResolve=()=>{const so=$("rEtapa").value==="brutos",pr=paraPremiere();$("rSyncBox").hidden=so;
 $("rMontar").textContent=pr?(so?"Gerar XML só dos brutos":"Gerar XML com a timeline"):so?"Mandar só os brutos":"Mandar brutos e montar timeline";
 $("rProjBox").hidden=$("rStatus").hidden=$("rConferir").hidden=pr;
 for(const x of document.querySelectorAll(".soResolve"))x.hidden=pr;for(const x of document.querySelectorAll(".soPremiere"))x.hidden=!pr};
$("rEtapa").onchange=$("rProg").onchange=rotuloResolve;
$("rMostrar").onclick=()=>{const a=(E.resolve_job||{}).arquivos;if(a&&a.length)api("/api/abrir",{caminho:a[0],revelar:true})};
$("rConferir").onclick=()=>resolveInfo();
$("rMontar").onclick=async()=>{const esc=$("rEscopo").value,rolo=$("rRolo").value,pj=$("rProj").value.trim();
 const pr=paraPremiere();
 if(!pr&&(!rInfo||!rInfo.aberto)){await resolveInfo();if(!rInfo.aberto)return alert(rInfo.erro||"Abra o DaVinci Resolve Studio com o projeto.")}
 const oque=esc==="projeto"?"todas as diárias":esc==="diaria"?"a diária "+rotDia(dAtual):"o cartão "+rolo+" da "+rotDia(dAtual);
 if(esc==="cartao"&&!rolo)return alert("Escolha o cartão.");
 const so=$("rEtapa").value==="brutos";
 const tit=pr?"Gerar o XML do Premiere"+(so?" só dos brutos":"")+": "+oque+"?":(so?"Mandar só os brutos: ":"Mandar os brutos e montar a timeline: ")+oque+"?",msg=pr?["Grava um XML por diária em 00_RELATORIOS, nos HDs marcados. A mídia não é tocada."]:["Vai para o projeto "+(pj||rInfo.projeto)+"."+(so?" Nenhuma timeline é criada ou mexida.":"")];
 if(!pr&&pj&&pj!==rInfo.projeto)msg.push("O projeto aberto ("+rInfo.projeto+") vai ser salvo e fechado, e o "+pj+" aberto (ou criado, se não existir).");
 if(await perguntar(tit,msg,[["sim",pr?"Gerar o XML":"Mandar para o Resolve"],["nao","Voltar","sec"]])!=="sim")return;
 const r=await api("/api/resolve_montar",{programa:$("rProg").value,escopo:esc,diaria:dAtual,rolo,etapa:$("rEtapa").value,sincronizar:$("rSync").checked,projeto_resolve:pj});
 if(r.erro)return alert(r.erro);$("rLog").textContent="começando…";atualizar()};
for(const id of ["dLoc","dEq","dNota"])$(id).oninput=()=>{dSujo=true};
$("dSalvar").onclick=async()=>{dSujo=true;if(await salvarDiaria())avisoBotao($("dSalvar"),"Salvo ✓")};
$("dOnda").onclick=async()=>{const b=$("dOnda");b.disabled=true;$("dOndaMsg").textContent="medindo cada câmera contra os gravadores das duas equipes (uns 20 s)…";
 try{if(!await salvarDiaria())return;const r=await diaria("/api/equipes_onda");if(!r)return;const o=r.onda||{};
  $("dOndaMsg").textContent=o.msg||(Object.entries(o.rolos||{}).map(([k,x])=>k+" → "+Object.entries(x.wavs||{}).map(([q,n])=>"equipe "+q+": "+n+" WAV").join(", ")).join(" · "));
  carregarDiaria()}finally{b.disabled=false}};
$("dPdf").onclick=async()=>{const b=$("dPdf");b.disabled=true;b.textContent="Gerando PDF…";
 try{if(!await salvarDiaria())return;const r=await diaria("/api/pdf_diaria");if(r&&r.pdf.length)api("/api/abrir",{caminho:r.pdf[0],revelar:true})}
 finally{b.disabled=false;b.textContent="Gerar PDF"}};
async function gerarFrames(rota,raw,d=dAtual){
 const b=raw===undefined?{diaria:d}:{diaria:d,raw};
 if(raw===undefined&&d===dAtual&&!await salvarDiaria())return;
 let r=await api(rota,b);
 if(r.raw_pendentes){const n=r.raw_pendentes,um=n===1;
  const v=await perguntar(n+(um?" clipe RAW da Canon está":" clipes RAW da Canon estão")+" sem imagem",["Só o DaVinci Resolve abre esse formato. O que você quer fazer?"],
   [["resolve",um?"Tirar a imagem pelo Resolve":"Tirar as imagens pelo Resolve","","Com o Resolve aberto: salva e fecha o projeto atual, tira os frames e reabre o projeto."],
    ["sem",um?"Gerar sem essa imagem":"Gerar sem essas "+n+" imagens","sec","O Resolve não é usado. Dá para refazer depois."],["nao","Voltar sem gerar nada","sec"]]);
  if(v!=="resolve"&&v!=="sem")return;
  r=await api(rota,{diaria:d,raw:v==="resolve"})}
 if(r.erro)return avisar("er","Não gerei os frames",r.erro);
 $("avisos").innerHTML="";await atualizar();
}
let fVisto=null;
function desenharFrames(){
 const j=E.frames_job,roda=!!j&&j.fase!=="fim";
 if(fVisto===null)fVisto=j&&!roda?j.inicio:0;  // aviso de antes de a tela abrir não volta
 $("dFrames").disabled=$("dBurnin").disabled=roda;$("dProg").hidden=!roda;
 if(roda){const p=j.t?100*j.k/j.t:0;$("fMsg").textContent=j.msg+(j.t?"":"…");$("fConta").textContent=j.t?j.k+" de "+j.t:"";
  $("fBar").parentNode.hidden=!j.t;$("fBar").style.width=p.toFixed(1)+"%";
  $("fQual").textContent=(j.tipo==="burnin"?"Frames com burn-in":"Folha de frames")+" da "+rotDia(j.diaria);return}
 if(!j||fVisto===j.inicio)return;
 fVisto=j.inicio;const d=j.diaria.split("_")[0],bi=j.tipo==="burnin";
 if(j.erro)return avisar("er",(bi?"Os frames":"A folha de frames")+" da "+d+(bi?" não saíram":" não saiu"),j.erro);
 const R=j.resultado,alvo=bi?R.pastas[0]:R.pdf[0],ac=[];
 if(alvo)ac.push([bi?"Abrir pasta":"Mostrar PDF no Finder",()=>api("/api/abrir",{caminho:alvo,revelar:!bi}).then(r=>r.erro&&avisar("er","Não abri a pasta",r.erro))]);
 if(R.raw_sem_imagem)ac.push(["Tirar os RAW pelo Resolve",()=>gerarFrames(bi?"/api/burnin":"/api/pdf_frames",true,j.diaria),"sec"]);
 const faltou=bi&&R.imagens<R.clipes,tit=bi?(faltou?R.imagens+" de "+R.clipes:R.imagens)+" frames da "+d+" prontos":"Folha de frames da "+d+" pronta";
 avisar(faltou||R.raw_sem_imagem||R.avisos.length?"av":"ok",tit,"Em "+R.hds.join(" e ")+"."+(R.raw_sem_imagem?" "+R.raw_sem_imagem+(R.raw_sem_imagem>1?" clipes RAW da Canon ficaram":" clipe RAW da Canon ficou")+" sem imagem.":""),
  R.avisos.filter(x=>!(R.raw_sem_imagem&&/RAW ainda sem frame/.test(x))),ac);
}
$("dFrames").onclick=()=>gerarFrames("/api/pdf_frames");
$("dBurnin").onclick=()=>gerarFrames("/api/burnin");
$("dCopiar").onclick=async()=>{if(!await salvarDiaria())return;await copiar($("dTexto").textContent);avisoBotao($("dCopiar"),"Copiado ✓")};
$("dMostrar").onclick=()=>dPdfs.length&&api("/api/abrir",{caminho:dPdfs[0],revelar:true}).then(r=>r.erro&&alert(r.erro));
$("cCancelar").onclick=()=>api("/api/cancelar_conferencia",{});
$("confTudo").onclick=async()=>{const n=E.historico.reduce((s,h)=>s+(h.bytes||0),0);
 if(await perguntar("Conferir tudo de novo?",["São "+H(n)+" por HD. Pode levar horas, e dá para cancelar. Enquanto isso, o app não descarrega cartões."],[["nao","Agora não","sec"],["sim","Conferir"]])==="sim")conferir("","")};
$("refazer").onclick=async()=>{const r=await api("/api/refazer",{});alert(r.erro||(r.feitos.length?(r.copiados.length?"Planilhas de log atualizadas:\n"+r.copiados.join("\n")+"\n\n":"")+"Relatórios refeitos:\n"+r.feitos.join("\n"):"Nenhuma diária nos destinos marcados."))};
$("addExtra").onclick=async()=>{const c=$("extra").value.trim();const r=await api("/api/extra",{caminho:c});if(r.erro)return alert(r.erro);$("extra").value="";tocou=true;novoExtra=c;assinatura="";await atualizar();novoExtra=null;planejar()};
for(const id of ["ndiaria","ncartao"])$(id).onchange=planejar;
$("fonte").onchange=async()=>{if($("fonte").value==="+"){$("fonte").value=fonteAntes;return novaFonte()}equipeDaFonte();planejar()};
$("data").addEventListener("change",()=>{dataMexida=!!$("data").value;planejar()});
$("origemManual").onchange=()=>{origem=null;dataMexida=false;desenharOrigens();planejar()};
setInterval(async()=>{const antes=assinatura;await atualizar();
 if(antes!==assinatura&&!(E.job&&E.job.fase!=="fim")){if(origem&&!E.volumes.find(v=>v.caminho===origem))origem=null;planejar()}},1500);
atualizar().then(()=>{if(location.hash==="#editar")abrirEditor()});
</script></body></html>"""

if __name__ == "__main__":
    sys.exit(main())
