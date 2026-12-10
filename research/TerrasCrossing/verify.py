"""Rebuild the first-crossing certificates using the pinned OMA proof and reduction sources."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("project", type=Path, help="built pinned formal-conjectures project")
parser.add_argument("registry", type=Path, help="open-math-agents checkout with the listed statements and reductions")
parser.add_argument("proof", type=Path, help="submitted logarithmic-gap proof from PR 244774")
args = parser.parse_args()
project = args.project.resolve()
registry = args.registry.resolve()
source = Path(__file__).resolve().parent
proof = args.proof.read_bytes()
if hashlib.sha1(b"blob " + str(len(proof)).encode() + b"\0" + proof).hexdigest() != "cac4ff156a1bb5a661507f5c56ee51a80f2160c5":
    raise SystemExit("Unexpected logarithmic-gap proof")
lean = subprocess.check_output(["elan", "which", "lean"], cwd=project, text=True).strip()
paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True).strip()
target = "CollatzConjecture.collatz_conjecture"
modules = [("statements", "oeis-a126241"), ("reductions", "oeis-a126241.R1"),
           ("reductions", target + ".R1"), ("reductions", target + ".R1.H2.R3"),
           ("reductions", target + ".R1.H1.R1")]
with tempfile.TemporaryDirectory(prefix="terras-crossing-") as directory:
    build = Path(directory)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(build), *(str((project / p).resolve()) for p in paths.split(os.pathsep))])

    def compile_file(path):
        path = Path(path)
        print(path, flush=True)
        subprocess.run([lean, "-o", str(path.with_suffix(".olean")), str(path)], cwd=build, env=env, check=True)

    for folder, slug in modules:
        prefix = "OMAStatements/S_" if folder == "statements" else "OMAReductions/R_"
        module = Path(prefix + slug.replace("-", "_").replace(".", "_") + ".lean")
        (build / module).parent.mkdir(exist_ok=True)
        (build / module).write_bytes((registry / folder / (slug + ".lean")).read_bytes())
        compile_file(module)
    (build / "Gap.lean").write_bytes(proof)
    compile_file("Gap.lean")
    for name in ("Known", "Order", "Verifier", "Ordinary", "Runs"):
        file = name + ".lean"
        (build / file).write_bytes((source / file).read_bytes())
        compile_file(file)
