"""Ensaio completo do Descarga com cartões sintéticos, sem HD, sem câmera e sem Resolve. Serve a dois programas:

    python3 testes/test_descarga.py                       os testes
    python3 testes/comparar.py VELHO/descarga.py NOVO/descarga.py    tudo o que as duas versões gravam é igual?
"""
import contextlib
import datetime as dt
import hashlib
import io
import itertools
import json
import os
import re
import subprocess
import sys
from pathlib import Path

DATA = dt.date(2026, 3, 10)
DIARIA = "D01_260310"
CFG = {"projeto": "FILME TESTE", "producao": "Produtora", "pasta": "FILME_TESTE", "hash": "xxh64", "copias_minimas": 2,
       "conferir_origem": True, "miniaturas": {"largura": 320, "janela": None},
       "especificacao": {"video": {"fps": "24000/1001", "largura": 640, "altura": 360, "audio_obrigatorio": True},
                         "audio": {"taxa": 48000, "bits": 24}},
       "ficha": [{"funcao": "Direção", "nome": "Pessoa Um"}],
       "fontes": [{"id": "A", "nome": "CAM A", "tipo": "camera", "pasta": "01_CAMERAS/CAM_A", "rolo": "A", "equipe": "1",
                   "curva": "slog3"},
                  {"id": "B", "nome": "CAM B", "tipo": "camera", "pasta": "01_CAMERAS/CAM_B", "rolo": "B", "equipe": "2"},
                  {"id": "SA", "nome": "Som 1", "tipo": "som", "pasta": "02_SOM-DIRETO/SOM_1", "rolo": "SA", "equipe": "1"},
                  {"id": "F", "nome": "Fotos", "tipo": "outro", "pasta": "03_OUTROS/FOTOS", "rolo": "F"}]}


def carregar(arquivo):
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(Path(arquivo).resolve().parent))  # os processos da medição do som também importam daqui
    import descarga
    assert Path(descarga.__file__).resolve() == Path(arquivo).resolve(), descarga.__file__
    return descarga


def _ff(*a):
    subprocess.run(["ffmpeg", "-v", "error", "-y", *map(str, a)], check=True)


def _tc(seg, fps=24):
    q = round(seg * fps)
    return f"15:{q // fps // 60:02d}:{q // fps % 60:02d}:{q % fps:02d}"


def criar_cartoes(raiz: Path):
    """Um 'set' de 80 s de som, gravado por duas câmeras e um gravador cujos relógios não batem por alguns décimos."""
    raiz.mkdir(parents=True)
    som = raiz / "set.wav"
    _ff("-f", "lavfi", "-i", "anoisesrc=d=80:r=48000:c=brown:a=0.6:seed=7", "-af", "tremolo=f=0.7:d=0.9", som)

    def cam(arq, ini, dur, atraso=0.0, fps="24000/1001", extra=()):
        arq.parent.mkdir(parents=True, exist_ok=True)
        _ff("-f", "lavfi", "-i", f"testsrc2=s=640x360:r={fps}:d={dur}", "-ss", ini, "-t", dur, "-i", som,
            "-map", "0:v", "-map", "1:a", "-c:v", "libx264", "-threads", 1, "-preset", "ultrafast", "-pix_fmt", "yuv420p",
            "-c:a", "aac", "-timecode", _tc(ini + atraso), "-fflags", "+bitexact", "-flags:v", "+bitexact", *extra, arq)

    clip = "M4ROOT/CLIP"
    cam(raiz / f"CARTAO_A1/{clip}/A001C001_260310AB.MP4", 8, 12)
    (raiz / f"CARTAO_A1/{clip}/A001C001_260310ABM01.XML").write_text(
        '<NonRealTimeMeta xmlns="urn:x"><CreationDate value="2026-03-10T15:00:08-03:00"/>'
        '<Device modelName="ILME-FX3" serialNo="123"/><Lens modelName="35mm"/>'
        '<VideoFrame captureFps="23.98p" formatFps="23.98p"/>'
        '<Item name="CaptureGammaEquation" value="s-log3-cine"/></NonRealTimeMeta>', encoding="utf-8")
    cam(raiz / f"CARTAO_A1/{clip}/A001C002_260310AB.MP4", 30, 14)
    em_pe = raiz / f"CARTAO_A1/{clip}/A001C003_260310AB.MP4"
    _ff("-display_rotation", 90, "-i", em_pe.with_name("A001C002_260310AB.MP4"), "-c", "copy", em_pe)
    (raiz / "CARTAO_A1/M4ROOT/MEDIAPRO.XML").write_text("<x/>")
    (raiz / "CARTAO_A1/.DS_Store").write_text("lixo")
    cam(raiz / f"CARTAO_A2/{clip}/A002C001_260310AB.MP4", 50, 10)
    cam(raiz / f"CARTAO_A2/{clip}/A002C002_260310AB.MP4", 62, 6, fps="30000/1001")
    cam(raiz / f"CARTAO_B1/{clip}/B001L001_260310AB.MP4", 10, 12, 0.5)
    for nome, ini, dur in (("CENA-001", 4, 44), ("CENA-002", 49, 22)):
        arq = raiz / f"CARTAO_SA1/PROJETO/{nome}.WAV"
        arq.parent.mkdir(parents=True, exist_ok=True)
        _ff("-ss", ini, "-t", dur, "-i", som, "-ac", 2, "-c:a", "pcm_s24le", "-write_bext", 1, "-metadata",
            f"time_reference={int((15 * 3600 + ini + 0.21) * 48000)}", "-metadata", "comment=sSPEED=023.976-ND sTRK1=MixL sTRK2=Boom",
            "-fflags", "+bitexact", arq)
    (raiz / "CARTAO_F1/DCIM").mkdir(parents=True)
    _ff("-f", "lavfi", "-i", "testsrc2=s=320x240:d=1", "-frames:v", 1, raiz / "CARTAO_F1/DCIM/DSC1.JPG")
    (raiz / "CARTAO_F1/DCIM/vazio.txt").write_bytes(b"")
    for i, p in enumerate(sorted(x for x in raiz.rglob("*") if x.is_file())):
        os.utime(p, (1773169200 + i, 1773169200 + i))


class Ensaio:
    def __init__(self, arquivo, pasta: Path, cartoes: Path):
        self.d, self.pasta, self.cartoes = carregar(arquivo), pasta, cartoes
        relogio = itertools.count()  # um minuto por consulta: o histórico ordena pela hora do fim
        self.d.agora = lambda: str(dt.datetime(2026, 3, 10, 12) + dt.timedelta(minutes=next(relogio)))
        self.d.disco_de = str  # as pastas de teste estão todas no mesmo disco: cada uma faz de conta que é um HD
        self.hds = [pasta / "HD1", pasta / "HD2"]
        for h in self.hds:
            h.mkdir(parents=True)
        self.projeto = pasta / "proj/projeto.json"
        self.projeto.parent.mkdir()
        self.projeto.write_text(json.dumps(CFG), encoding="utf-8")
        self.cfg = self.d.carregar_projeto(self.projeto)
        self.raizes = [h / CFG["pasta"] for h in self.hds]
        self.rel = [r / DIARIA / "00_RELATORIOS" for r in self.raizes]

    def plano(self, cartao, fonte, destinos=None, **k):
        return self.d.planejar(self.cfg, str(self.cartoes / cartao), fonte, [str(x) for x in destinos or self.hds],
                               k.pop("data", DATA), **k)

    def descarregar(self, cartao, fonte, destinos=None, antes=None, **k):
        job = self.d.Trabalho(self.cfg, self.plano(cartao, fonte, destinos, **k))
        if antes:
            antes(job)
        self.d.executar(job)
        return job

    def alvo(self, hd, pasta, rolo, arquivo):
        return self.raizes[hd] / DIARIA / pasta / rolo / arquivo

    def indice(self, hd=0):
        return json.loads((self.raizes[hd] / "_DESCARGAS/descargas.json").read_text(encoding="utf-8"))["rolos"]


def diaria_completa(e: Ensaio) -> dict:
    """Descarrega tudo e tira todos os relatórios. Devolve o que cada função respondeu."""
    r = {}
    for c, f in (("CARTAO_A1", "A"), ("CARTAO_B1", "B"), ("CARTAO_SA1", "SA"), ("CARTAO_F1", "F"), ("CARTAO_A2", "A")):
        j = e.descarregar(c, f)
        r[c] = [j.status, j.msg, j.resultado, sorted(x[10:] for x in j.eventos)]
    r["repetido"] = [x["rolo"] for x in e.plano("CARTAO_A1", "A")["ja_descarregado"]]
    e.d.salvar_info_diaria(e.rel, {"locacao": "Praça", "equipe": "Duas equipes", "nota": "Choveu <muito> & parou"})
    r["onda"] = e.d.equipes_pela_onda(e.cfg, e.rel, DIARIA)
    r["resumo"] = e.d.resumo_diaria(e.cfg, e.rel, DIARIA)
    r["folha"] = e.d.folha_diaria(e.cfg, e.rel, DIARIA, pdf=False, raw=False)
    r["burnin"] = e.d.frames_burnin(e.cfg, e.rel, DIARIA, 640, raw=False)
    r["xml_brutos"] = e.d.premiere_diaria(e.cfg, e.rel, DIARIA, so_brutos=True)
    r["xml_sync"] = e.d.premiere_diaria(e.cfg, e.rel, DIARIA)
    r["xml_texto"] = e.d.texto_premiere([r["xml_brutos"], r["xml_sync"]])
    r["simulado"] = e.d.renumerar(e.cfg, e.raizes, {"A001": "A009"}, simular=True)
    r["renumerado"] = e.d.renumerar(e.cfg, e.raizes, {"A001": "A002", "A002": "A001"})
    r["refeito"] = e.d.refazer_relatorios(e.cfg, e.raizes)
    r["historico"] = e.d.historico(e.cfg, [str(h) for h in e.hds])
    r["proximo"] = [(p["diaria"], p["rolo"], p["avisos"]) for p in
                    (e.plano("CARTAO_A2", "A", data=DATA + dt.timedelta(days=1)), e.plano("CARTAO_B1", "B"))]
    with contextlib.redirect_stdout(io.StringIO()) as tela:
        r["verificar"] = e.d.verificar(e.raizes[0])
    r["verificar_tela"] = tela.getvalue()
    return r


_HORAS = [(re.compile(x), y) for x, y in (
    (r"\d{4}-\d\d-\d\d[T _]\d\d[:h]?\d\d[:m]?\d\d(\.\d+)?([+-]\d\d:?\d\d|Z)?", "<HORA>"),
    (r"\b\d{2}/\d{2}/\d{4},? (às )?\d\d[:h]\d\d(:\d\d)?", "<HORA>"),
    (r"\d\d:\d\d–\d\d:\d\d", "<HORA>"), (r"\b1\.[12][0-9]\b", "<VERSAO>"), (r"renumerado_[\w-]+", "renumerado_<HORA>"),
    (r"\b(c4)[1-9A-HJ-NP-Za-km-z]{88}\b", "<C4>"))]


def normal(t: str) -> str:
    for padrao, por in _HORAS:
        t = padrao.sub(por, t)
    return t


def retrato(pasta: Path) -> dict:
    """{arquivo: conteúdo} de tudo o que ficou no disco, sem a hora e sem o número da versão."""
    out = {}
    for p in sorted(x for x in pasta.rglob("*") if x.is_file()):
        dados = p.read_bytes()
        try:
            v = dados.decode("utf-8")
            if p.suffix == ".json":  # as threads dos HDs gravam as chaves na ordem em que terminam
                v = json.dumps(json.loads(v), ensure_ascii=False, indent=1, sort_keys=True)
            v = normal(v)
        except UnicodeDecodeError:
            v = hashlib.sha256(dados).hexdigest()
        out[normal(str(p.relative_to(pasta)))] = v
    return out
