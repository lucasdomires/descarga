"""Testes do Descarga: python3 testes/test_descarga.py (precisa de ffmpeg e ffprobe; não usa HD, câmera nem Resolve)."""
import contextlib
import datetime as dt
import errno
import hashlib
import io
import json
import os
import random
import shutil
import subprocess
import tempfile
import threading
import unittest
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from collections import Counter
from http.server import ThreadingHTTPServer
from pathlib import Path
from unittest import mock

import cenario
from cenario import CFG, DATA, DIARIA

ARQUIVO = Path(__file__).resolve().parents[1] / "descarga.py"
CLIPE = "M4ROOT/CLIP/A001C001_260310AB.MP4"
CAM_A = "01_CAMERAS/CAM_A"


def setUpModule():
    global TMP, _tmp
    _tmp = tempfile.TemporaryDirectory()
    TMP = Path(_tmp.name).resolve()
    (TMP / "casa").mkdir()
    os.environ["HOME"] = str(TMP / "casa")  # não mexe nas preferências do app instalado
    tempfile.tempdir = str(TMP)  # a LUT temporária é só deste teste
    cenario.criar_cartoes(TMP / "cartoes")


def tearDownModule():
    tempfile.tempdir = None
    _tmp.cleanup()


class Base(unittest.TestCase):
    def setUp(self):
        self.pasta = Path(tempfile.mkdtemp(dir=TMP))
        self.e = cenario.Ensaio(ARQUIVO, self.pasta, TMP / "cartoes")
        self.d = self.e.d

    def tearDown(self):
        shutil.rmtree(self.pasta)

    def nao_formata(self, job):
        self.assertNotIn("PODE FORMATAR", job.msg)
        if job.resultado:
            self.assertFalse(job.resultado["pode_formatar"])


class Copia(Base):
    def test_copia_boa(self):
        j = self.e.descarregar("CARTAO_A1", "A")
        self.assertEqual(("ok", "A001", True), (j.status, j.resultado["rolo"], j.resultado["pode_formatar"]), j.msg)
        org = TMP / "cartoes/CARTAO_A1"
        for hd in (0, 1):
            base = self.e.raizes[hd] / DIARIA / CAM_A / "A001"
            for rel in j.plano["arquivos"]:
                self.assertEqual((org / rel).read_bytes(), (base / rel).read_bytes())
                self.assertEqual(int((org / rel).stat().st_mtime), int((base / rel).stat().st_mtime))
            self.assertFalse([x for x in base.rglob("*") if x.name == ".DS_Store" or self.d.PARCIAL in x.name])
            self.assertTrue(list((base / "ascmhl").glob("*.mhl")))
            self.assertEqual("ok", self.e.indice(hd)["A001"]["status"])
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(0, self.d.verificar(self.e.raizes[1]))

    def test_um_hd_so_nao_formata(self):
        j = self.e.descarregar("CARTAO_F1", "F", self.e.hds[:1])
        self.assertEqual("ok", j.status)
        self.nao_formata(j)

    def test_retomada_le_o_que_ja_estava(self):
        alvo = self.e.alvo(0, CAM_A, "A001", CLIPE)
        alvo.parent.mkdir(parents=True)
        shutil.copy2(TMP / "cartoes/CARTAO_A1" / CLIPE, alvo)
        resto = alvo.with_name("X.MP4" + self.d.PARCIAL)
        resto.write_bytes(b"pela metade")
        outro = self.e.alvo(1, CAM_A, "A001", CLIPE)
        outro.parent.mkdir(parents=True)
        shutil.copy2(alvo, outro)  # este já está nos dois: só é conferido contra o cartão
        j = self.e.descarregar("CARTAO_A1", "A", rolo="A001")
        self.assertTrue(j.resultado["pode_formatar"], j.msg)
        self.assertFalse(resto.exists())

    def test_retomada_acha_copia_velha_corrompida(self):
        for hd in (0, 1):
            alvo = self.e.alvo(hd, CAM_A, "A001", CLIPE)
            alvo.parent.mkdir(parents=True)
            dados = bytearray((TMP / "cartoes/CARTAO_A1" / CLIPE).read_bytes())
            dados[1000] ^= 1  # um bit trocado, mesmo tamanho
            alvo.write_bytes(dados)
        j = self.e.descarregar("CARTAO_A1", "A", rolo="A001")
        self.assertEqual("falhou", j.status)
        self.assertEqual(1, j.resultado["arquivos_com_erro"])
        self.nao_formata(j)

    def test_retomada_espera_o_cartao(self):
        """Leitor lento: os HDs terminam antes do cartão e têm de esperar o hash dele."""
        self.e.descarregar("CARTAO_F1", "F")
        ler = self.d.hash_arquivo

        def lento(p, *a):
            if "cartoes" in str(p):
                threading.Event().wait(0.3)
            return ler(p, *a)
        self.d.hash_arquivo = lento
        try:
            j = self.e.descarregar("CARTAO_F1", "F", rolo="F001")
        finally:
            self.d.hash_arquivo = ler
        self.assertTrue(j.resultado["pode_formatar"], j.msg)

    @unittest.skipUnless(cenario.sys.platform == "darwin", "só no macOS")
    def test_le_e_grava_no_disco_de_verdade(self):
        """Sem cache na cópia e na conferência, e gravação forçada ao fim de cada arquivo."""
        pedidos = Counter()
        original = self.d.fcntl

        class Espia:
            F_NOCACHE, F_FULLFSYNC = 48, 51

            @staticmethod
            def fcntl(fd, op, *a):
                pedidos[(op, *a)] += 1
                return original.fcntl(fd, op, *a)
        self.d.fcntl = Espia
        try:
            self.e.descarregar("CARTAO_F1", "F")
        finally:
            self.d.fcntl = original
        # 2 arquivos: 2 leituras do cartão, 4 gravações, 4 conferências nos HDs, 2 releituras do cartão
        self.assertEqual(12, pedidos[(48, 1)], pedidos)
        self.assertEqual(4 + 5, pedidos[(51,)], pedidos)  # 4 de mídia; relatório e índice em cada HD, e a numeração do Mac

    def test_nao_sobrescreve_outro_tamanho(self):
        alvo = self.e.alvo(1, CAM_A, "A001", CLIPE)
        alvo.parent.mkdir(parents=True)
        alvo.write_bytes(b"outra coisa")
        j = self.e.descarregar("CARTAO_A1", "A", rolo="A001")
        self.assertEqual("falhou", j.status)
        self.assertEqual(b"outra coisa", alvo.read_bytes())
        self.assertFalse(self.e.alvo(0, CAM_A, "A001", CLIPE).exists())
        self.nao_formata(j)

    def test_hd_que_grava_errado(self):
        """O HD 2 devolve um byte diferente na releitura."""
        rename = os.rename

        def estraga(a, b):
            rename(a, b)
            if "HD2" in str(b) and str(b).endswith("A001C002_260310AB.MP4"):
                with open(b, "r+b") as f:
                    f.seek(500)
                    f.write(b"\x00\x01\x02\x03")
        os.rename = estraga
        try:
            j = self.e.descarregar("CARTAO_A1", "A")
        finally:
            os.rename = rename
        self.assertEqual(("falhou", 1), (j.status, j.resultado["copias_boas"]))
        self.nao_formata(j)
        self.assertFalse((self.e.raizes[1] / DIARIA / CAM_A / "A001/ascmhl").exists())

    def test_cartao_que_le_diferente(self):
        """O cartão dá outro conteúdo na segunda leitura: a cópia bate com a primeira, mas não pode formatar."""
        cartao = self.pasta / "CARTAO_RUIM"
        shutil.copytree(TMP / "cartoes/CARTAO_F1", cartao)

        def antes(job):
            mudar = job.mudar_fase

            def f(fase):
                if fase == "conferindo":
                    p = cartao / "DCIM/DSC1.JPG"
                    b = bytearray(p.read_bytes())
                    b[50] ^= 1
                    p.write_bytes(b)
                mudar(fase)
            job.mudar_fase = f
        j = self.e.descarregar(cartao, "F", antes=antes)
        self.assertEqual(("falhou", 1), (j.status, j.resultado["origem_com_erro"]))
        self.nao_formata(j)

    def test_hd_sem_permissao(self):
        p = self.e.raizes[1] / DIARIA / "03_OUTROS"
        p.mkdir(parents=True)
        p.chmod(0o500)
        try:
            j = self.e.descarregar("CARTAO_F1", "F")
        finally:
            p.chmod(0o700)
        self.assertEqual(("falhou", 1), (j.status, j.resultado["copias_boas"]))
        self.nao_formata(j)

    def test_cancelar(self):
        def antes(job):
            job.andou_copia = lambda n: setattr(job, "cancelar", True)
        j = self.e.descarregar("CARTAO_A1", "A", antes=antes)
        self.assertEqual("cancelado", j.status)
        self.nao_formata(j)
        self.assertFalse(list(self.e.hds[0].rglob("*" + self.d.PARCIAL)))

    def test_hd_cheio(self):
        self.d.MARGEM_LIVRE = 1 << 60
        try:
            j = self.e.descarregar("CARTAO_F1", "F")
        finally:
            self.d.MARGEM_LIVRE = 1024 ** 3
        self.assertEqual("falhou", j.status)
        self.assertIn("falta espaço", j.msg)
        self.assertFalse(list(self.e.hds[0].rglob("DSC1.JPG*")))

    def test_hashes(self):
        for alg, vazio, abc in (("xxh64", "ef46db3751d8e999", "44bc2cf5ad770999"),
                                ("md5", "d41d8cd98f00b204e9800998ecf8427e", "900150983cd24fb0d6963f7d28e17f72")):
            h = self.d.novo_hash(alg)
            self.assertEqual(vazio, h.hexdigest())
            h.update(b"a")
            h.update(b"bc")
            self.assertEqual(abc, h.hexdigest())


    def test_tirar_o_cartao_depois_da_conferencia(self):
        cartao = self.pasta / "CARTAO_F"
        shutil.copytree(TMP / "cartoes/CARTAO_F1", cartao)

        def antes(job):
            mudar = job.mudar_fase

            def f(fase):
                if fase == "lendo metadados e frames":
                    shutil.rmtree(cartao)
                mudar(fase)
            job.mudar_fase = f
        j = self.e.descarregar(cartao, "F", antes=antes)
        self.assertEqual("ok", j.status, j.msg)
        self.assertEqual("ok", self.e.indice()["F001"]["status"])


def io_erro(*a, **k):
    raise OSError(errno.EIO, "Input/output error")


class CopiaComDefeito(Base):
    """Cartão, leitor e HD que falham no meio: nada pode sumir calado."""
    def cair_no(self, n):
        """O leitor some na leitura do arquivo n."""
        certo, vez = self.d.copiar_arquivo, iter(range(1, 99))
        return mock.patch.object(self.d, "copiar_arquivo", lambda *a: io_erro() if next(vez) == n else certo(*a))

    def test_pasta_ilegivel_no_cartao_nao_copia(self):
        cartao = self.pasta / "CARTAO"
        shutil.copytree(TMP / "cartoes/CARTAO_A1", cartao)
        ruim = cartao / "M4ROOT/CLIP2"
        ruim.mkdir()
        (ruim / "A001C009_260310AB.MP4").write_bytes(b"x")
        for modo in (0o000, 0o400):  # não abre a pasta; abre, mas não lê os dados dos arquivos
            ruim.chmod(modo)
            try:
                with self.assertRaisesRegex(self.d.Falhou, "CLIP2"):
                    self.e.plano(cartao, "A")
            finally:
                ruim.chmod(0o700)

    def test_leitor_que_cai_retoma_com_o_mesmo_numero(self):
        with self.cair_no(3):
            j = self.e.descarregar("CARTAO_A1", "A")
        self.assertEqual("falhou", j.status)
        self.assertIn("NÃO FORMATE", j.msg)
        self.nao_formata(j)
        p = self.e.plano("CARTAO_A1", "A")
        self.assertEqual(["A001"], [x["rolo"] for x in p["ja_descarregado"]])
        self.assertIn("parou no meio", p["ja_descarregado"][0]["interrompido"])
        j = self.e.descarregar("CARTAO_A1", "A", rolo="A001")
        self.assertTrue(j.resultado["pode_formatar"], j.msg)
        self.assertNotIn("interrompido", self.e.indice()["A001"])

    def test_leitor_que_cai_no_primeiro_arquivo_nao_prende_o_numero(self):
        with self.cair_no(1):
            self.e.descarregar("CARTAO_A1", "A")
        self.assertEqual("A001", self.e.plano("CARTAO_A1", "A")["rolo"])
        self.assertTrue(self.e.descarregar("CARTAO_A1", "A").resultado["pode_formatar"])

    def test_leitura_que_falha_no_meio_do_arquivo_nao_deixa_parcial(self):
        with mock.patch.object(self.d, "novo_hash", lambda alg: mock.Mock(update=io_erro)):
            j = self.e.descarregar("CARTAO_F1", "F")
        self.assertEqual("falhou", j.status)
        self.assertFalse(list(self.pasta.rglob("*" + self.d.PARCIAL)))

    def test_retomada_que_cai_nao_apaga_o_que_ja_estava_bom(self):
        self.e.descarregar("CARTAO_A1", "A")
        with mock.patch.object(self.d, "achar_ffprobe", io_erro):
            j = self.e.descarregar("CARTAO_A1", "A", rolo="A001")
        self.assertEqual("falhou", j.status)
        self.assertEqual("ok", self.e.indice()["A001"]["status"])

    def test_metadado_estranho_vira_alerta(self):
        certo = self.d.sondar
        with mock.patch.object(self.d, "sondar", lambda fp, a, cfg: {}["x"] if a.name.endswith("C001_260310AB.MP4") else certo(fp, a, cfg)):
            j = self.e.descarregar("CARTAO_A1", "A")
        self.assertTrue(j.resultado["pode_formatar"], j.msg)
        self.assertEqual(1, j.resultado["clipes_com_alerta"])
        self.assertIn("não consegui ler os metadados", (self.e.rel[0] / "A001_tecnico.csv").read_text(encoding="utf-8-sig"))

    def test_relatorio_que_falha_nao_perde_o_indice(self):
        with mock.patch.object(self.d, "escrever_relatorios", lambda *a: {}["x"]):
            j = self.e.descarregar("CARTAO_F1", "F")
        self.assertEqual("ok", self.e.indice()["F001"]["status"])
        self.assertIn("relatórios", j.msg)

    def test_um_arquivo_ilegivel_no_hd_nao_condena_os_outros(self):
        certo, ruim = self.d.hash_arquivo, self.e.alvo(1, CAM_A, "A001", CLIPE)
        with mock.patch.object(self.d, "hash_arquivo", lambda p, *a: io_erro() if p == ruim else certo(p, *a)):
            j = self.e.descarregar("CARTAO_A1", "A")
        self.assertEqual("falhou", j.status)
        self.assertEqual([CLIPE], [x["arquivo"] for x in j.resultado["erros"]])
        self.assertIn("erro ao ler", j.resultado["erros"][0]["destinos"][str(self.e.raizes[1])])
        self.nao_formata(j)

    def test_indice_danificado_volta_dos_relatorios(self):
        self.e.descarregar("CARTAO_A1", "A")
        self.e.descarregar("CARTAO_B1", "B")
        for estrago in (lambda t: t[:300], lambda t: "\0" * len(t)):
            ix = self.e.raizes[0] / "_DESCARGAS/descargas.json"
            ix.write_text(estrago(ix.read_text(encoding="utf-8")), encoding="utf-8")
            self.assertLessEqual({"A001", "B001"}, set(self.d.ler_indice(self.e.raizes[:1])))
            p = self.e.plano("CARTAO_F1", "F", rolo="F001")
            self.assertIn("danificado", " ".join(p["avisos"]))
            self.e.descarregar("CARTAO_F1", "F", rolo="F001")
            self.assertEqual({"A001", "B001", "F001"}, set(self.e.indice(0)))
            self.assertNotIn("danificado", " ".join(self.e.plano("CARTAO_A2", "A")["avisos"]))
        self.assertEqual(2, len(list((self.e.raizes[0] / "_DESCARGAS").glob("descargas_danificado*"))))

    def test_numeracao_danificada_fica_guardada_e_avisa(self):
        self.e.descarregar("CARTAO_A1", "A")
        nj = self.e.projeto.with_name("numeracao.json")
        nj.write_text(nj.read_text(encoding="utf-8")[:40], encoding="utf-8")
        for _ in range(2):  # o aviso continua enquanto o arquivo guardado estiver lá
            self.assertIn("numeração", " ".join(self.e.plano("CARTAO_A2", "A")["avisos"]))
        self.assertEqual(40, len(next(self.e.projeto.parent.glob("numeracao_danificado*")).read_text(encoding="utf-8")))

    def test_duas_pastas_no_mesmo_disco_sao_uma_copia(self):
        with mock.patch.object(self.d, "disco_de", lambda r: "um só"):
            self.assertIn("mesmo disco", " ".join(self.e.plano("CARTAO_F1", "F")["avisos"]))
            j = self.e.descarregar("CARTAO_F1", "F")
            self.nao_formata(j)
            self.assertEqual(1, j.resultado["copias_boas"])
            self.assertFalse(self.d.conferir_de_novo(self.e.cfg, self.e.raizes, [DIARIA], "F001")[0]["pode"])
        self.assertTrue(self.d.conferir_de_novo(self.e.cfg, self.e.raizes, [DIARIA], "F001")[0]["pode"])

    def test_o_mesmo_destino_duas_vezes_e_um_so(self):
        self.assertEqual(1, len(self.e.plano("CARTAO_F1", "F", [self.e.hds[0], str(self.e.hds[0]) + "/"])["destinos"]))


class Frames(Base):
    def test_lut_gravada_enquanto_outro_clipe_le(self):
        """Quem lê a LUT durante a gravação tem de achar o arquivo inteiro: frame sumia calado na primeira leva."""
        arq = Path(self.d.lut_curva("slog3"))
        inteira, parar, curtas = arq.stat().st_size, threading.Event(), []

        def vigia():
            while not parar.is_set():
                if arq.stat().st_size != inteira:
                    curtas.append(1)
        t = threading.Thread(target=vigia)
        t.start()
        for _ in range(20):
            self.d.lut_curva.cache_clear()
            self.d.lut_curva("slog3")
        parar.set()
        t.join()
        self.assertEqual(0, len(curtas), "leituras que pegaram a LUT pela metade")


    def test_faixa_e_rotacao(self):
        """Uma leitura do ffprobe responde faixa legal e câmera em pé; arquivo quebrado não derruba."""
        v = self.pasta / "legal.mov"
        cenario._ff("-f", "lavfi", "-i", "testsrc2=s=320x180:d=0.2", "-c:v", "prores_ks", "-color_range", "tv", v)
        for graus in (90, 180):
            cenario._ff("-display_rotation", graus, "-i", v, "-c", "copy", v.with_name(f"r{graus}.mov"))
        (self.pasta / "quebrado.mov").write_bytes(b"nada")
        self.assertEqual([(True, False), (True, True), (True, False), (False, False)],
                         [self.d._quadro(str(self.pasta / x)) for x in ("legal.mov", "r90.mov", "r180.mov", "quebrado.mov")])

    def test_raw_fica_pendente_ate_ter_frame(self):
        cartao = self.pasta / "CARTAO_RAW"
        cartao.mkdir()
        shutil.copy2(TMP / "cartoes/CARTAO_B1/M4ROOT/CLIP/B001L001_260310AB.MP4", cartao / "C1.CRM")
        self.e.descarregar(cartao, "B")
        a = (self.e.cfg, self.e.rel, DIARIA)
        self.assertEqual([1, 1], [len(self.d.raw_da_diaria(*a)), len(self.d.raw_pendentes(*a))])
        still = self.d.still_raw(self.e.rel[0], "B001", Path("C1.CRM"))
        still.parent.mkdir(parents=True, exist_ok=True)
        still.write_bytes(b"jpg")
        self.assertEqual([1, 0], [len(self.d.raw_da_diaria(*a)), len(self.d.raw_pendentes(*a))])


class Som(Base):
    def motor(self, nome):
        os.environ["DESCARGA_SYNC"] = nome
        self.d._vdsp.cache_clear()
        self.assertEqual(nome == "", bool(self.d._vdsp()) or cenario.sys.platform != "darwin")

    def tearDown(self):
        self.motor("")
        super().tearDown()

    def test_correlacao_nos_dois_motores(self):
        r = random.Random(3)
        wav = [r.gauss(0, 1) for _ in range(9000)]
        cam = [0.2 * v + 0.02 * r.gauss(0, 1) + 5 for v in wav[2345:6345]]  # mais baixo, com ruído e fora do zero
        meio_mudo = [0.0] * 5000 + wav[:4000]
        casos = [(cam, wav), ([r.gauss(0, 1) for _ in range(4000)], wav), ([0.0] * 4000, wav), (cam, [0.0] * 9000),
                 (wav[500:2500], meio_mudo), (wav[:4000], wav[:4000]), (wav[:10], wav)]
        saidas = []
        for nome in ("", "python"):
            self.motor(nome)
            s = [self.d._correlacionar(c, x) for c, x in casos]
            saidas.append([(round(p, 2), round(q, 3), round(f, 2)) for p, q, f in s])
            self.assertAlmostEqual(2345, s[0][0], delta=0.5)
            self.assertGreater(s[0][1], 0.95)
            self.assertGreater(s[0][2], self.d.SYNC_FOLGA)
            self.assertFalse(s[1][1] >= self.d.SYNC_COEF and s[1][2] >= self.d.SYNC_FOLGA, s[1])  # sem relação: não casa
            self.assertEqual([(0.0, 0.0, 0.0)] * 2, s[2:4])  # silêncio
            self.assertAlmostEqual(5500, s[4][0], delta=0.5)
        self.assertEqual(*saidas)

    def test_diaria_nos_dois_motores(self):
        for c, f in (("CARTAO_A1", "A"), ("CARTAO_B1", "B"), ("CARTAO_SA1", "SA")):
            self.e.descarregar(c, f)
        xmls = []
        for nome in ("", "python"):
            self.motor(nome)
            r = self.d.premiere_diaria(self.e.cfg, self.e.rel, DIARIA)
            self.assertEqual(4, sum(x.get("medido", 0) for x in r["colocados"].values()), r["colocados"])
            xmls.append(Path(r["arquivos"][0]).read_text(encoding="utf-8"))
        self.assertEqual(*xmls)

    def test_hd_que_nao_estava_na_medicao(self):
        for c, f in (("CARTAO_A2", "A"), ("CARTAO_B1", "B"), ("CARTAO_SA1", "SA")):
            self.e.descarregar(c, f)
        a = (self.e.cfg, self.e.rel, DIARIA)
        self.assertTrue(self.d.equipes_pela_onda(*a)["medido"])
        um, dois = (p / "SA001.json" for p in self.e.rel)
        certo = json.loads(um.read_text(encoding="utf-8"))["entrada"]["equipe_som_clipes"]
        d = json.loads(dois.read_text(encoding="utf-8"))
        del d["entrada"]["equipe_som_clipes"]
        dois.write_text(json.dumps(d), encoding="utf-8")
        self.assertEqual("já medido", self.d.equipes_pela_onda(*a, refazer=False)["msg"])
        self.assertEqual(certo, json.loads(dois.read_text(encoding="utf-8"))["entrada"]["equipe_som_clipes"])


class Consertos(Base):
    def rolo(self, rolo="A001", hd=0, dia=DIARIA):
        return json.loads((self.e.raizes[hd] / dia / f"00_RELATORIOS/{rolo}.json").read_text(encoding="utf-8"))

    def conferir(self, raizes=None, rolo="A001"):
        return self.d.conferir_de_novo(self.e.cfg, raizes or self.e.raizes, [DIARIA], rolo)[0]

    def estragar(self, hd):
        """O caso do B003: um HD ficou sem um arquivo, e o cartão ficou "com erro"."""
        self.e.descarregar("CARTAO_A1", "A")
        alvo = self.e.alvo(hd, CAM_A, "A001", CLIPE)
        bom = alvo.read_bytes()
        alvo.write_bytes(b"x" + bom[1:])
        return alvo, bom

    def test_erro_aparece_e_o_conserto_libera(self):
        alvo, bom = self.estragar(1)
        c = self.conferir()
        self.assertEqual((False, False, 1), (c["ok"], c["pode"], len(c["problemas"])), c)
        self.assertEqual(("com erro", False), (self.e.indice(0)["A001"]["status"], self.e.indice(1)["A001"]["pode_formatar"]))
        alvo.unlink()
        self.assertEqual("faltando", self.conferir()["problemas"][0]["erro"])
        alvo.write_bytes(bom)
        self.assertFalse(self.conferir(self.e.raizes[1:])["pode"])  # só um HD plugado: confere, mas não libera
        c = self.conferir()
        self.assertEqual((True, True), (c["ok"], c["pode"]), c)
        self.assertEqual("ok", self.e.indice(1)["A001"]["status"])
        self.assertEqual(4, len(self.rolo()["entrada"]["historico"]))  # inclusive a feita só com o HD 2

    def test_um_hd_so_nao_derruba_o_que_ja_estava_liberado(self):
        self.e.descarregar("CARTAO_A1", "A")
        self.assertTrue(self.conferir(self.e.raizes[:1])["pode"])

    def test_sem_hash_do_cartao_nao_libera(self):
        self.estragar(1)[0].write_bytes((TMP / "cartoes/CARTAO_A1" / CLIPE).read_bytes())
        for r in self.e.raizes:
            j = r / DIARIA / "00_RELATORIOS/A001.json"
            d = json.loads(j.read_text(encoding="utf-8"))
            d["clipes"][0]["origem"] = "DIFERENTE (abc)"
            d["entrada"].update(pode_formatar=False, status="com erro")
            j.write_text(json.dumps(d), encoding="utf-8")
        c = self.conferir()
        self.assertEqual((False, False), (c["ok"], c["pode"]))
        self.assertIn("monte o cartão", c["msg"])

    def test_retirado_nao_vira_pode_formatar(self):
        for hd in (0, 1):
            (self.estragar(0)[0] if hd == 0 else self.e.alvo(1, CAM_A, "A001", CLIPE)).unlink()
        self.assertFalse(self.conferir()["pode"])
        arqs = self.d.arquivos_do_cartao(self.e.cfg, self.e.raizes, DIARIA, "A001")
        self.assertEqual([CLIPE], [a["arquivo"] for a in arqs if a["falta"]])
        with self.assertRaises(self.d.Falhou):
            self.d.marcar_retirados(self.e.cfg, self.e.raizes, DIARIA, "A001", [CLIPE], " ")
        self.d.marcar_retirados(self.e.cfg, self.e.raizes, DIARIA, "A001", [CLIPE], "teste de lente")
        c = self.conferir()
        self.assertEqual((True, False), (c["ok"], c["pode"]), c)
        with contextlib.redirect_stdout(io.StringIO()) as tela:
            self.assertEqual(0, self.d.verificar(self.e.raizes[0]))
        self.assertIn("retirados de propósito", tela.getvalue())
        self.assertIn("teste de lente", (self.e.rel[1] / f"RELATORIO_{DIARIA}.html").read_text(encoding="utf-8"))
        self.d.marcar_retirados(self.e.cfg, self.e.raizes, DIARIA, "A001", [], "")
        self.assertFalse(any("retirado" in c for c in self.rolo()["clipes"]))

    def test_mudar_de_diaria(self):
        """O caso 15/16 da D08: um cartão muda, depois o outro, e a diária vazia sai da lista."""
        self.e.descarregar("CARTAO_A1", "A")
        self.e.descarregar("CARTAO_B1", "B")
        self.d.salvar_info_diaria(self.e.rel, {"locacao": "Praça"})
        midia = {p.relative_to(r / DIARIA): (p.stat().st_ino, p.stat().st_mtime_ns) for r in self.e.raizes[:1]
                 for p in (r / DIARIA / "01_CAMERAS").rglob("*") if p.is_file()}
        nova = "D01_260309"
        self.assertTrue(self.d.mudar_diaria(self.e.cfg, self.e.raizes, ["A001"], nova, simular=True)["simulado"])
        self.assertFalse((self.e.raizes[0] / nova).exists())
        for rolo in ("A001", "B001"):
            self.assertEqual([], self.d.mudar_diaria(self.e.cfg, self.e.raizes, [rolo], nova)["avisos"])
        for hd, r in enumerate(self.e.raizes):
            self.assertEqual([nova], sorted(self.d.diarias_existentes([r])))
            self.assertEqual({nova}, {e["diaria"] for e in self.e.indice(hd).values()})
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(0, self.d.verificar(r))
        r = self.e.raizes[0]
        self.assertEqual(midia, {p.relative_to(r / nova): (p.stat().st_ino, p.stat().st_mtime_ns)
                                 for p in (r / nova / "01_CAMERAS").rglob("*") if p.is_file()})
        self.assertEqual("Praça", self.d.ler_info_diaria([r / nova / "00_RELATORIOS"])["locacao"])
        self.assertEqual({nova}, {e["diaria"] for e in self.d.numeracao(self.e.cfg).values()})

    def test_mudar_de_diaria_que_falha_desfaz(self):
        self.e.descarregar("CARTAO_A1", "A")
        antes = cenario.retrato(self.e.raizes[0] / DIARIA), cenario.retrato(self.e.raizes[1] / DIARIA)
        certo, n = self.d.gravar_json, []

        def falha(p, dados):
            if p.name == "descargas.json":
                n.append(p)
                if len(n) == 2:
                    raise OSError("HD saiu")
            certo(p, dados)
        self.addCleanup(setattr, self.d, "gravar_json", certo)
        self.d.gravar_json = falha
        with self.assertRaises(self.d.Falhou) as e:
            self.d.mudar_diaria(self.e.cfg, self.e.raizes, ["A001"], "D01_260309")
        self.assertIn("Desfiz tudo", str(e.exception))
        self.assertEqual(antes, tuple(cenario.retrato(r / DIARIA) for r in self.e.raizes))
        self.assertEqual([DIARIA], sorted(self.d.diarias_existentes(self.e.raizes)))
        self.assertEqual({DIARIA}, {self.e.indice(h)["A001"]["diaria"] for h in (0, 1)})

    def test_renumerar_leva_o_nome_do_repetido(self):
        self.e.descarregar("CARTAO_B1", "B")
        j = self.e.rel[0] / "B001.json"
        d = json.loads(j.read_text(encoding="utf-8"))
        d["entrada"]["rolo"], d["clipes"][0]["repetido"] = "B009", "B001"
        (self.e.rel[0] / "B009.json").write_text(json.dumps(d), encoding="utf-8")
        self.d.renumerar(self.e.cfg, self.e.raizes, {"B001": "B002"})
        self.assertEqual("B002", self.rolo("B009")["clipes"][0]["repetido"])


class Numeracao(Base):
    def test_dias_e_rolos(self):
        p = self.e.plano("CARTAO_F1", "F")
        self.assertEqual((DIARIA, "F001"), (p["diaria"], p["rolo"]))
        self.e.descarregar("CARTAO_F1", "F")
        self.assertEqual([DIARIA, "F002", "F001"], [(q := self.e.plano("CARTAO_F1", "F"))["diaria"], q["rolo"],
                                                    q["ja_descarregado"][0]["rolo"]])
        self.assertEqual("D02_260311", self.e.plano("CARTAO_F1", "F", data=DATA + dt.timedelta(days=1))["diaria"])

    def test_hd_novo_com_indice(self):
        """HD novo no meio do filme: só o índice e a pasta da última diária bastam para seguir a numeração."""
        for r in self.e.raizes:
            (r / "D07_260309").mkdir(parents=True)
            (r / "_DESCARGAS").mkdir()
            (r / "_DESCARGAS/descargas.json").write_text(json.dumps(
                {"rolos": {"B012": {"rolo": "B012", "fonte": "B", "diaria": "D07_260309", "status": "ok"}}}))
        p = self.e.plano("CARTAO_B1", "B")
        self.assertEqual(("D08_260310", "B013"), (p["diaria"], p["rolo"]))

    def hds_novos(self, nome="NOVO"):
        hs = [self.pasta / f"{nome}{i}" for i in (1, 2)]
        for h in hs:
            h.mkdir()
        return hs

    def test_hds_novos_sem_nada_seguem_a_numeracao_do_mac(self):
        """O caso da D08 do CPI: os HDs do filme foram embora e a diária extra entrou em dois SSDs vazios."""
        for r in self.e.raizes:
            (r / "D07_260309").mkdir(parents=True)
            (r / "_DESCARGAS").mkdir()
            (r / "_DESCARGAS/descargas.json").write_text(json.dumps({"rolos": {
                k: {"rolo": k, "fonte": f, "diaria": "D07_260309", "status": "ok", "impressao": k, "fim": "2026-03-09"}
                for k, f in (("B012", "B"), ("SA008", "SA"), ("A002", "A"))}}))
        self.e.plano("CARTAO_B1", "B")  # basta o app ter visto os HDs uma vez
        novos = self.hds_novos()
        shutil.rmtree(self.e.hds[0])
        shutil.rmtree(self.e.hds[1])
        p = self.e.plano("CARTAO_B1", "B", novos)
        self.assertEqual(("D08_260310", "B013"), (p["diaria"], p["rolo"]))
        self.assertTrue(any("guardada neste Mac" in a for a in p["avisos"]), p["avisos"])
        self.assertEqual("SA009", self.e.plano("CARTAO_SA1", "SA", novos)["rolo"])
        p = self.e.plano("CARTAO_A2", "A", novos)  # o reel A002 é de outro cartão, que só este Mac conhece
        self.assertEqual("A003", p["rolo"])
        self.assertIn("D07_260309", " ".join(p["avisos"]))
        j = self.e.descarregar("CARTAO_B1", "B", novos)
        self.assertEqual(("ok", "B013"), (j.status, j.resultado["rolo"]), j.msg)
        self.assertEqual("SA008", self.e.plano("CARTAO_SA1", "SA", novos, rolo="SA008")["rolo"])  # à mão, só avisa

    def test_mesmo_cartao_em_outros_hds_mantem_o_numero(self):
        self.e.descarregar("CARTAO_F1", "F", rolo="F005")
        p = self.e.plano("CARTAO_F1", "F", self.hds_novos())
        self.assertEqual(("F005", []), (p["rolo"], p["ja_descarregado"]))

    def test_renumerar_vale_para_a_numeracao_do_mac(self):
        self.e.descarregar("CARTAO_F1", "F", rolo="F005")
        self.d.renumerar(self.e.cfg, self.e.raizes, {"F005": "F002"})
        self.assertEqual({"F002"}, set(self.d.numeracao(self.e.cfg)))

    def test_cancelada_nao_entra_na_numeracao_do_mac(self):
        self.e.descarregar("CARTAO_F1", "F", antes=lambda j: setattr(j, "cancelar", True))
        self.assertEqual({}, self.d.numeracao(self.e.cfg))

    def test_mesma_diaria_com_outra_data_avisa(self):
        self.e.descarregar("CARTAO_F1", "F")
        p = self.e.plano("CARTAO_B1", "B", data=DATA + dt.timedelta(days=1), n_diaria=1)
        self.assertTrue(any(DIARIA in a for a in p["confirmar"]), p["confirmar"])
        self.assertEqual([], self.e.plano("CARTAO_B1", "B")["confirmar"])

    def test_sem_historico_nenhum_avisa(self):
        self.assertTrue(any("primeiro cartão" in a for a in self.e.plano("CARTAO_F1", "F")["avisos"]))

    def cartao(self, nome, clipes):
        """Cartão Sony de mentira: {nome do clipe: (modelo, hora, conteúdo)}."""
        pasta = self.pasta / nome / "M4ROOT/CLIP"
        pasta.mkdir(parents=True)
        for c, (modelo, hora, dados) in clipes.items():
            (pasta / f"{c}.MP4").write_bytes(dados)
            (pasta / f"{c}M01.XML").write_text(f'<r xmlns="urn:x"><CreationDate value="{hora}-03:00"/>'
                                               f'<Device modelName="{modelo}" serialNo="4294967295"/></r>', encoding="utf-8")
        return self.pasta / nome

    def hoje(self, dia):
        certo = self.d.hoje_da_diaria
        self.addCleanup(setattr, self.d, "hoje_da_diaria", certo)
        self.d.hoje_da_diaria = lambda cfg, agora=None: dia

    def cameras(self):
        for f, nome in zip(self.e.cfg["fontes"], ("CAM A · Sony FX3", "CAM B · Sony FX30")):
            f["nome"] = nome

    def planejar(self, cartao, fonte, **k):
        return self.d.planejar(self.e.cfg, str(cartao), fonte, [str(h) for h in self.e.hds], **k)

    def test_caso_da_d08_modelo_letra_e_data(self):
        """Clipes com a letra A, gravados pela FX30 (CAM B) na noite do dia 15 até depois da meia-noite."""
        self.cameras()
        c = self.cartao("D08", {"A008C001_261215OC": ("ILME-FX30", "2026-12-15T18:10:00", b"1"),
                                "A008C002_261216OC": ("ILME-FX30", "2026-12-16T00:20:00", b"22")})
        self.hoje(dt.date(2026, 12, 16))  # descarregado na tarde seguinte
        certo, errado = self.planejar(c, "B"), self.planejar(c, "A")
        self.assertEqual(("D01_261215", "B", "ILME-FX30"), (certo["diaria"], certo["fonte_sugerida"], certo["camera"]))
        self.assertEqual(1, len(certo["confirmar"]), certo["confirmar"])  # só a letra
        self.assertIn("letra A", certo["confirmar"][0])
        self.assertEqual("B", errado["fonte_sugerida"])
        self.assertIn("CAM B", errado["confirmar"][0])
        self.assertTrue(any("16/12/2026" in x for x in self.planejar(c, "B", data=dt.date(2026, 12, 16))["confirmar"]))

    def test_modelo_sem_confundir_fx3_com_fx30(self):
        self.cameras()
        for modelo, letra, fonte in (("ILME-FX3", "", "A"), ("ILME-FX3A", "", "A"), ("ILME-FX30", "A", "B"), ("", "B", "B"),
                                     ("ILME-FX9", "Z", None)):
            self.assertEqual(fonte, self.d.sugerir_fonte(self.e.cfg, modelo, letra), modelo)
        self.e.cfg["fontes"][1]["nome"] = "CAM B · Sony FX3"  # duas iguais: quem decide é a letra
        self.assertEqual("B", self.d.sugerir_fonte(self.e.cfg, "ILME-FX3", "B"))
        self.assertIsNone(self.d.sugerir_fonte(self.e.cfg, "ILME-FX3", ""))

    def test_relogio_errado_e_dois_dias(self):
        self.hoje(dt.date(2026, 12, 16))
        velho = self.cartao("V", {"A001C001_240101AA": ("ILME-FX3", "2024-01-01T10:00:00", b"1")})
        self.assertTrue(any("relógio" in x for x in self.planejar(velho, "A")["confirmar"]))
        dois = self.cartao("2", {"A002C001_261214AA": ("ILME-FX3", "2026-12-14T10:00:00", b"1"),
                                 "A002C002_261215AA": ("ILME-FX3", "2026-12-15T10:00:00", b"1")})
        p = self.planejar(dois, "A")
        self.assertEqual(("D01_261215", []), (p["diaria"], p["confirmar"]))
        self.assertTrue(any("mais de um dia" in x for x in p["avisos"]))

    def test_clipe_repetido_sai_da_conta_mas_e_copiado(self):
        velho = (TMP / "cartoes/CARTAO_B1/M4ROOT/CLIP/B001L001_260310AB.MP4")
        self.e.descarregar("CARTAO_B1", "B")
        novo = self.pasta / "cartoes2/VOLTOU"
        shutil.copytree(TMP / "cartoes/CARTAO_B1", novo, copy_function=shutil.copy2)
        shutil.copy2(TMP / "cartoes/CARTAO_A2/M4ROOT/CLIP/A002C001_260310AB.MP4", novo / "M4ROOT/CLIP/B002L001_260310AB.MP4")
        falso = novo / "M4ROOT/CLIP/DIFERENTE/B001L001_260310AB.MP4"  # mesmo nome e tamanho, outro conteúdo: conta
        falso.parent.mkdir()
        falso.write_bytes(bytes(b ^ 1 for b in velho.read_bytes()))
        self.e.cartoes = novo.parent
        j = self.e.descarregar("VOLTOU", "B")
        self.assertTrue(j.resultado["pode_formatar"], j.msg)
        self.assertIn("1 clipe já estava", j.msg)
        self.assertTrue((self.e.raizes[0] / DIARIA / "01_CAMERAS/CAM_B/B002/M4ROOT/CLIP" / velho.name).is_file())
        b2 = next(d for d in self.d.rolos_da_pasta(self.e.rel[0]) if d["entrada"]["rolo"] == "B002")
        self.assertEqual(["B001"], [c["repetido"] for c in b2["fora"]])
        self.assertEqual(2, sum(c["arquivo"].endswith(".MP4") for c in b2["clipes"]))
        self.assertEqual(1, sum(x["nome"] == velho.name and "DIFERENTE" not in str(x["arq"])
                                for x in self.d.midia_diaria(self.e.raizes[0] / DIARIA, self.e.cfg)))
        self.assertIn("1 repetido do B001", (self.e.rel[0] / f"RELATORIO_{DIARIA}.html").read_text(encoding="utf-8"))
        # tirou o original do HD: o repetido volta a contar
        self.d.marcar_retirados(self.e.cfg, self.e.raizes, DIARIA, "B001", ["M4ROOT/CLIP/" + velho.name], "fica o do B002")
        b2 = next(d for d in self.d.rolos_da_pasta(self.e.rel[0]) if d["entrada"]["rolo"] == "B002")
        self.assertNotIn("fora", b2)

    def test_virada(self):
        for hora, dia in ((5, 9), (6, 10)):
            self.assertEqual(dt.date(2026, 3, dia), self.d.hoje_da_diaria(self.e.cfg, dt.datetime(2026, 3, 10, hora, 59)))

    def test_origem_e_destino_trocados(self):
        for origem, destino in ((self.e.hds[0], self.e.hds[0]), (self.pasta / "nada", self.e.hds[0])):
            with self.assertRaises(self.d.Falhou):
                self.d.planejar(self.e.cfg, str(origem), "A", [str(destino)], DATA)
        with self.assertRaises(self.d.Falhou):
            self.d.planejar(self.e.cfg, str(TMP / "cartoes/CARTAO_A1"), "A", [], DATA)


class Diaria(Base):
    def test_diaria_completa(self):
        r = cenario.diaria_completa(self.e)
        self.assertEqual({"ok"}, {r[c][0] for c in ("CARTAO_A1", "CARTAO_B1", "CARTAO_SA1", "CARTAO_F1", "CARTAO_A2")})
        self.assertEqual((0, ["A001"]), (r["verificar"], r["repetido"]))
        self.assertEqual((6, 6), (r["burnin"]["imagens"], r["burnin"]["clipes"]))
        # renumerado: o cartão 1 virou A002, com mídia, relatório e frames juntos
        for hd in (0, 1):
            self.assertTrue(self.e.alvo(hd, CAM_A, "A002", CLIPE).is_file())
            self.assertEqual("CARTAO_A1", self.e.indice(hd)["A002"]["volume"])
        # sync: o gravador está 0,21 s adiantado (5 quadros em 23,976); a CAM B, 0,5 s
        for arq in r["xml_sync"]["arquivos"]:
            ET.parse(arq)
        conf = sum((Counter(x) for x in r["xml_sync"]["colocados"].values()), Counter())
        self.assertGreaterEqual(conf["medido"], 5, conf)


class LinhaDeComando(Base):
    def rodar(self, *args):
        with contextlib.redirect_stdout(io.StringIO()) as tela, contextlib.redirect_stderr(tela):
            cod = self.d.main([str(x) for x in args])
        return cod, tela.getvalue()

    def test_comandos(self):
        pj, hds, dia = ("--projeto", self.e.projeto), self.e.hds, ("--diaria", DIARIA)
        for cartao, fonte in (("CARTAO_B1", "B"), ("CARTAO_SA1", "SA")):
            args = ("copiar", *pj, "--origem", TMP / "cartoes" / cartao, "--fonte", fonte, "--data", DATA, "--destinos", *hds)
            cod, tela = self.rodar(*args)
            self.assertEqual(0, cod, tela)
            self.assertIn("PODE FORMATAR", tela)
        self.assertEqual(2, self.rodar(*args)[0])  # o mesmo cartão de novo
        for args, texto in ((("resumo", *hds, *pj, *dia, "--nota", "Choveu"), "Choveu"),
                            (("frames", *hds, *pj, *dia, "--sem-pdf", "--sem-raw"), "1 clipes"),
                            (("burnin", *hds, *pj, *dia, "--largura", 320, "--sem-raw"), "1 de 1 frames"),
                            (("resolve", hds[0], *pj, *dia, "--premiere"), "PREMIERE_" + DIARIA),
                            (("relatorio", *hds, *pj), "refeito"),
                            (("renumerar", *hds, *pj, "--trocar", "B001=B005"), "só simulei"),
                            (("renumerar", *hds, *pj, "--trocar", "B001=B005", "--sim"), "feito"),
                            (("verificar", self.e.raizes[1]), "TUDO CONFERE")):
            cod, tela = self.rodar(*args)
            self.assertEqual(0, cod, (args[0], tela))
            self.assertIn(texto, tela)
        self.assertTrue((self.e.raizes[0] / DIARIA / "01_CAMERAS/CAM_B/B005").is_dir())
        self.assertEqual(1, self.rodar("resumo", self.pasta, *pj, "--diaria", "D09_260310")[0])


@unittest.skipUnless(cenario.sys.platform == "darwin", "o app é de Mac")
class Atualizacao(Base):
    """Um GitHub de mentira: _baixar responde a página da versão e o zip."""

    def montar(self, pasta, versao):
        r = pasta / "Descarga.app/Contents"
        (r / "Resources").mkdir(parents=True)
        (r / "MacOS").mkdir()
        shutil.copy("/usr/bin/true", r / "MacOS/Descarga")
        (r / "Info.plist").write_text('<plist version="1.0"><dict><key>CFBundleExecutable</key><string>Descarga</string>'
                                      "<key>CFBundleIdentifier</key><string>teste</string></dict></plist>")
        (r / "Resources/descarga.py").write_text(f'#\nVERSAO = "{versao}"\n')
        subprocess.run(["codesign", "--force", "--deep", "-s", "-", str(r.parent)], check=True, capture_output=True)
        return r.parent

    def setUp(self):
        super().setUp()
        self.app = self.montar(self.pasta / "Aplicativos", "1.0")
        self.publicar("99.1")
        self.d.pasta_global = lambda: self.pasta / "global"
        (self.pasta / "global").mkdir()
        self.d._baixar = lambda url: json.dumps(self.pagina).encode() if "api.github.com" in url else self.zip

    def publicar(self, versao, dentro=None):
        novo = self.montar(Path(tempfile.mkdtemp(dir=self.pasta)), dentro or versao)
        subprocess.run(["ditto", "-c", "-k", "--keepParent", str(novo), str(self.pasta / "n.zip")], check=True)
        self.zip = (self.pasta / "n.zip").read_bytes()
        self.pagina = {"tag_name": "v" + versao, "assets": [{
            "name": "Descarga.app.zip", "digest": "sha256:" + hashlib.sha256(self.zip).hexdigest(),
            "browser_download_url": f"https://github.com/{self.d.REPO}/releases/download/v{versao}/Descarga.app.zip"}]}

    def versao(self, app):
        return (app / "Contents/Resources/descarga.py").read_text().split('"')[1]

    def test_so_avisa_versao_mais_nova(self):
        self.assertEqual("99.1", self.d.versao_nova()["versao"])
        for tag in ("v" + self.d.VERSAO, "v1.9", "teste", None):
            self.pagina["tag_name"] = tag
            self.assertIsNone(self.d.versao_nova(), tag)

    def test_troca_e_guarda_a_anterior(self):
        self.d.atualizar_app(self.d.versao_nova(), self.app)
        self.assertEqual("99.1", self.versao(self.app))
        self.assertEqual("1.0", self.versao(self.pasta / "global/versao_anterior/Descarga.app"))
        self.assertEqual(["Descarga.app"], [x.name for x in self.app.parent.iterdir()])

    def test_na_duvida_nao_troca(self):
        boa = self.d.versao_nova()
        self.publicar("99.1", dentro="98")
        casos = [dict(boa, sha256="sha256:0"), dict(boa, sha256=""), dict(boa, zip="https://outro.com/Descarga.app.zip"),
                 self.d.versao_nova()]
        for nova in casos:
            with self.assertRaises(self.d.Falhou):
                self.d.atualizar_app(nova, self.app)
        self.zip = b"nao e zip"
        with self.assertRaises(self.d.Falhou):
            self.d.atualizar_app(dict(boa, sha256="sha256:" + hashlib.sha256(self.zip).hexdigest()), self.app)
        self.assertEqual("1.0", self.versao(self.app))
        self.assertEqual(["Descarga.app"], [x.name for x in self.app.parent.iterdir()])

    def test_troca_que_falha_devolve_o_app(self):
        certo, d = os.rename, self.d

        def falha(a, b):
            if Path(b) == self.app and "velho" not in str(a):
                raise OSError("sem permissão")
            certo(a, b)
        os.rename = falha
        try:
            with self.assertRaises(d.Falhou):
                d.atualizar_app(d.versao_nova(), self.app)
        finally:
            os.rename = certo
        self.assertEqual("1.0", self.versao(self.app))


class Tela(Base):
    def setUp(self):
        super().setUp()
        self.est = self.d.Estado(self.e.cfg)
        self.srv = ThreadingHTTPServer(("127.0.0.1", 0), self.d.fazer_handler(self.est))
        threading.Thread(target=self.srv.serve_forever, daemon=True).start()

    def tearDown(self):
        self.srv.shutdown()
        self.srv.server_close()
        super().tearDown()

    def pedir(self, caminho, corpo=None, token=None):
        r = urllib.request.Request(f"http://127.0.0.1:{self.srv.server_port}{caminho}",
                                   None if corpo is None else json.dumps(corpo).encode(),
                                   {"X-Token": token or self.est.token})
        with urllib.request.urlopen(r) as f:
            b = f.read()
        return json.loads(b) if caminho.startswith("/api") else b.decode()

    def test_token(self):
        for corpo in (None, {}):
            with self.assertRaises(urllib.error.HTTPError) as c:
                self.pedir("/api/estado" if corpo is None else "/api/cancelar", corpo, "errado")
            self.assertEqual(403, c.exception.code)
            c.exception.close()

    def test_descarga_pela_tela(self):
        self.assertIn("<title>Descarga</title>", self.pedir("/"))
        b = {"origem": str(TMP / "cartoes/CARTAO_F1"), "fonte": "F", "destinos": [str(h) for h in self.e.hds],
             "data": DATA.isoformat()}
        self.assertEqual("F001", self.pedir("/api/planejar", b)["plano"]["rolo"])
        self.assertEqual({"ok": True}, self.pedir("/api/iniciar", b))
        for _ in range(200):
            j = self.pedir("/api/estado")["job"]
            if j["fase"] == "fim":
                break
            threading.Event().wait(0.05)
        self.assertTrue(j["resultado"]["pode_formatar"], j["msg"])
        self.assertIn("já foi descarregado", self.pedir("/api/iniciar", b)["erro"])
        self.assertIn("só abro arquivos", self.pedir("/api/abrir", {"caminho": "/etc/hosts"})["erro"])

    def test_dois_cliques_comecam_uma_copia_so(self):
        b = {"origem": str(TMP / "cartoes/CARTAO_A1"), "fonte": "A", "destinos": [str(h) for h in self.e.hds], "data": DATA.isoformat()}
        juntos, certo, out = threading.Barrier(2), self.d.planejar, []

        def planejar(*a):
            p = certo(*a)
            juntos.wait(10)
            return p
        with mock.patch.object(self.d, "planejar", planejar):
            ts = [threading.Thread(target=lambda: out.append(self.pedir("/api/iniciar", b))) for _ in range(2)]
            for t in ts:
                t.start()
            for t in ts:
                t.join()
        self.assertEqual(1, out.count({"ok": True}), out)
        self.assertTrue(self.esperar("job")["resultado"]["pode_formatar"])

    def test_trava_e_consertos_pela_tela(self):
        b = {"origem": str(TMP / "cartoes/CARTAO_B1"), "fonte": "A", "destinos": [str(h) for h in self.e.hds], "data": DATA.isoformat()}
        duvidas = self.pedir("/api/planejar", b)["plano"]["confirmar"]
        self.assertEqual(1, len(duvidas))
        self.assertIn("não bate", self.pedir("/api/iniciar", b)["erro"])
        self.assertIsNone(self.pedir("/api/estado")["job"])
        self.assertEqual({"ok": True}, self.pedir("/api/iniciar", {**b, "confirmado": duvidas}))
        self.esperar("job")
        rolo = self.e.indice()["A001"]
        self.assertEqual(duvidas, rolo["confirmado"])
        self.assertEqual({"ok": True}, self.pedir("/api/conferir", {"diaria": DIARIA, "rolo": "A001"}))
        c = self.esperar("conf_job")
        self.assertTrue(c["cartoes"][0]["pode"], c)
        self.assertEqual(c["t"], c["k"])
        arqs = self.pedir("/api/arquivos", {"diaria": DIARIA, "rolo": "A001"})["arquivos"]
        self.assertIn("motivo", self.pedir("/api/retirar", {"diaria": DIARIA, "rolo": "A001", "arquivos": [arqs[0]["arquivo"]]})["erro"])
        r = self.pedir("/api/mudar_diaria", {"diaria": DIARIA, "rolo": "A001", "todos": True, "para": "D02_260311"})
        self.assertEqual("D02_260311", self.e.indice(1)["A001"]["diaria"], r)
        self.assertIn("inválida", self.pedir("/api/mudar_diaria", {"diaria": "D02_260311", "rolo": "A001", "para": "D02_269999"})["erro"])

    def esperar(self, qual):
        for _ in range(400):
            j = self.pedir("/api/estado")[qual]
            if j and j["fase"] == "fim":
                return j
            threading.Event().wait(0.05)
        self.fail(f"{qual} não terminou")

    def test_nova_fonte_e_equipe_ficam_no_projeto(self):
        self.e.descarregar("CARTAO_A1", "A")
        self.est.usar(self.d.carregar_projeto(Path(self.e.cfg["_caminho"])))
        antes = self.est.cfg["fontes"]
        self.assertEqual({"ok": True, "equipe": "3"}, self.pedir("/api/nova_equipe", {"equipe": " 3 "}))
        self.pedir("/api/nova_equipe", {"equipe": "3"})
        nova = {"nome": "CAM D", "tipo": "camera", "rolo": "D", "pasta": "01_CAMERAS/CAM_D", "curva": "slog3", "equipe": "Drone"}
        self.assertEqual("D", self.pedir("/api/nova_fonte", {"fonte": nova})["id"])
        self.assertIn("prefixo", self.pedir("/api/nova_fonte", {"fonte": nova})["erro"])  # repetida não entra
        self.assertIn("erro", self.pedir("/api/nova_fonte", {"fonte": {**nova, "rolo": "E", "pasta": "../fora"}}))
        self.assertIn("erro", self.pedir("/api/nova_equipe", {"equipe": " "}))
        lido = self.d.carregar_projeto(Path(self.est.cfg["_caminho"]))
        self.assertEqual((antes, "CAM D", ["3"]), (lido["fontes"][:-1], lido["fontes"][-1]["nome"], lido["equipes"]))
        pl = self.d.planejar(lido, str(TMP / "cartoes/CARTAO_B1"), "D", [str(h) for h in self.e.hds], DATA)
        self.assertEqual("D001", pl["rolo"][:1] + "001")
        salvo = self.d.validar_projeto(json.loads(json.dumps(lido)), lido, {"A"})  # o editor não perde a equipe nova
        self.assertEqual(["3"], salvo["equipes"])

    def test_aviso_no_celular(self):
        d, saiu = self.d, []
        d.pasta_global = lambda: self.pasta
        d.mandar_aviso = lambda canal, texto, urgente=False, insistir=False: saiu.append((canal, texto, urgente))

        def rodar(cartao, fonte, **k):
            j = d.Trabalho(self.e.cfg, self.e.plano(cartao, fonte, **k))
            d.descarregar_e_avisar(j)
            return j
        rodar("CARTAO_F1", "F")
        self.assertEqual([], saiu)  # desligado: nada sai
        self.assertIn("ligue", self.pedir("/api/aviso", {"testar": True})["erro"])
        canal = self.pedir("/api/aviso", {"ligar": True})["aviso"]["canal"]
        self.assertEqual(canal, self.pedir("/api/aviso", {"ligar": True})["aviso"]["canal"])
        self.assertRegex(canal, r"^descarga-[a-z0-9]{12}$")
        rodar("CARTAO_A1", "A")
        self.assertTrue(saiu[-1][1].startswith("A001: PODE FORMATAR") and not saiu[-1][2], saiu)
        rodar("CARTAO_B1", "B", destinos=self.e.hds[:1])
        self.assertTrue("NÃO FORMATE" in saiu[-1][1] and saiu[-1][2], saiu)
        certo, d._executar = d._executar, lambda job: (_ for _ in ()).throw(d.Falhou("HD sumiu /Volumes/X"))
        rodar("CARTAO_SA1", "SA")
        d._executar = certo
        self.assertTrue("NÃO FORMATE" in saiu[-1][1] and saiu[-1][2], saiu)
        self.assertFalse([x for x in saiu if self.e.cfg["projeto"] in x[1] or "/Volumes" in x[1]])
        j = d.Trabalho(self.e.cfg, self.e.plano("CARTAO_A2", "A"))
        j.cancelar, n = True, len(saiu)
        d.descarregar_e_avisar(j)
        self.assertEqual(("cancelado", n), (j.status, len(saiu)))
        d.mandar_aviso = lambda *a, **k: (_ for _ in ()).throw(d.Falhou("sem internet"))
        self.assertTrue(rodar("CARTAO_SA1", "SA").resultado["pode_formatar"])  # sem internet a descarga vale igual
        self.assertEqual({}, self.pedir("/api/aviso", {"ligar": False})["aviso"])

    def test_ficha_grande_vai_para_o_fim_do_resumo(self):
        self.e.descarregar("CARTAO_A1", "A")
        rolos = [json.loads((self.e.rel[0] / "A001.json").read_text(encoding="utf-8"))]
        for n, no_fim in ((12, False), (13, True)):
            cfg = dict(self.e.cfg, ficha=[{"funcao": f"F{i}", "nome": f"Nome{i}"} for i in range(n)])
            h = self.d.resumo_html(self.d.resumo_dados(rolos, DIARIA, cfg, {}))
            self.assertEqual((no_fim, 1), (h.index("Nome0<") > h.index("Descargas"), h.count(f"Nome{n - 1}<")))

    def test_atualizar_espera_o_trabalho(self):
        self.assertIsNone(self.pedir("/api/estado")["nova"])
        self.assertIn("última versão", self.pedir("/api/atualizar", {})["erro"])
        self.est.nova = {"versao": "99", "pagina": "p", "zip": "", "sha256": ""}
        self.assertEqual({"versao": "99", "pagina": "p"}, self.pedir("/api/estado")["nova"])
        self.est.rj = {"fase": "rodando"}
        self.assertIn("espere", self.pedir("/api/atualizar", {})["erro"])

    def test_premiere_com_erro_nao_trava(self):
        self.e.descarregar("CARTAO_SA1", "SA")
        (self.e.raizes[0] / "D02_260311").mkdir()
        self.est.prefs["destinos"] = [str(h) for h in self.e.hds]
        b = {"programa": "premiere", "etapa": "brutos"}
        self.assertIn("erro", self.pedir("/api/resolve_montar", {**b, "escopo": "projeto"}))
        self.assertEqual({"ok": True}, self.pedir("/api/resolve_montar", {**b, "escopo": "diaria", "diaria": DIARIA}))
        while self.est.rj["fase"] != "fim":
            threading.Event().wait(0.02)

    def test_editor_do_projeto(self):
        self.e.descarregar("CARTAO_F1", "F")
        self.est.prefs["destinos"] = [str(h) for h in self.e.hds]
        novo = json.loads(json.dumps(CFG))
        novo["fontes"][3]["rolo"] = "Z"
        self.assertIn("CONFIRMAR", self.pedir("/api/salvar_projeto", {"projeto": novo})["erro"])
        self.assertEqual({"ok": True}, self.pedir("/api/salvar_projeto", {"projeto": CFG}))


if __name__ == "__main__":
    unittest.main()
