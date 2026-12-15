"""Roda o ensaio completo em duas versões do descarga.py e compara cada arquivo gravado e cada resposta."""
import difflib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import cenario

if __name__ == "__main__" and sys.argv[1] == "--um":  # processo à parte: um por versão
    arquivo, pasta, cartoes, saida = sys.argv[2:]
    e = cenario.Ensaio(arquivo, Path(pasta) / "t", Path(cartoes))
    t = time.time()
    r = cenario.diaria_completa(e)
    foto = cenario.retrato(Path(pasta) / "t")
    foto["<respostas>"] = cenario.normal(json.dumps(r, ensure_ascii=False, indent=1, default=str, sort_keys=True))
    Path(saida).write_text(json.dumps([foto, time.time() - t]), encoding="utf-8")
elif __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp).resolve()
        cenario.criar_cartoes(tmp / "cartoes")
        fotos = []
        for arq in sys.argv[1:3]:
            shutil.rmtree(tmp / "t", ignore_errors=True)
            (tmp / "casa").mkdir(exist_ok=True)
            subprocess.run([sys.executable, __file__, "--um", str(Path(arq).resolve()), str(tmp), str(tmp / "cartoes"),
                            str(tmp / "r.json")], check=True, env={**os.environ, "HOME": str(tmp / "casa")})
            fotos.append(json.loads((tmp / "r.json").read_text(encoding="utf-8")))
    (a, ta), (b, tb) = fotos
    ruins = [k for k in sorted(set(a) | set(b)) if a.get(k) != b.get(k)]
    for k in ruins:
        print(f"DIFERENTE {k}")
        print("\n".join(list(difflib.unified_diff((a.get(k) or "").splitlines(), (b.get(k) or "").splitlines(),
                                                  lineterm="", n=0))[:12]))
    print(f"{len(a)} arquivos na velha, {len(b)} na nova, {len(ruins)} diferente(s). Tempo: {ta:.1f} s e {tb:.1f} s")
    sys.exit(bool(ruins))
