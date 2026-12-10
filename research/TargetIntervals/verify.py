"""Rebuild against the Left to Solve Lean project and Said Duran's source archive."""
import argparse
import hashlib
import os
import subprocess
import tempfile
from pathlib import Path
from zipfile import ZipFile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("project", type=Path, help="built formal-conjectures checkout")
parser.add_argument("archive", type=Path, help="Zenodo source archive, record 23003500")
args = parser.parse_args()
root = Path(__file__).resolve().parent
project = args.project.resolve()
expected = "a3c20737f2da4fc57a1dfcc9adbe7645d652a1668050b1f5fc6c37a905ebf9da"
if hashlib.sha256(args.archive.read_bytes()).hexdigest() != expected:
    raise SystemExit("Unexpected Garner source checksum")

garner = """cadena_completa Momentos Maximos Resto Supervivencia Banda rachas
RachasEnteras UmbralRachas Reloj Producto Palabras SalidaPalabras Ventana ParametrosVentana
Hormigas Ensayo Repeticion Guardias ConteoEnsayos Lagartijas Martas Tejonas Alpacas""".split()
prior = "CollatzOrbitIntersection TwoRunClock Replay PositiveReplay ExitCriterion PowerTargets".split()
study = "Transport Intervals GapCriterion Octave Root Scales CostFloor SmallSource BlockDelay Ordinary".split()
lean = subprocess.check_output(["elan", "which", "lean"], cwd=project, text=True).strip()
paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True)
with tempfile.TemporaryDirectory(prefix="collatz-intervals-") as directory:
    build = Path(directory)
    with ZipFile(args.archive) as source:
        for module in garner:
            name, = [name for name in source.namelist() if name.endswith("/" + module + ".lean")]
            (build / (module + ".lean")).write_bytes(source.read(name))
    subprocess.run(["patch", "-p1", "-i", str(root / "garner-4.33.patch")], cwd=build, check=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(build), *(str((project / p).resolve())
                                           for p in paths.strip().split(os.pathsep))])
    for where, modules in ((build, garner), (root / "prior", prior), (root, study)):
        for module in modules:
            print(module, flush=True)
            subprocess.run([lean, "-o", str(build / (module + ".olean")), module + ".lean"],
                           cwd=where, env=env, check=True)
