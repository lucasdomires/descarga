"""Testes do Descarga: python3 testes/test_descarga.py (precisa de ffmpeg e ffprobe; não usa HD, câmera nem Resolve)."""
import contextlib
import datetime as dt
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
        self.assertEqual(4, pedidos[(51,)], pedidos)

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
