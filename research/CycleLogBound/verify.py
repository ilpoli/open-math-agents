"""Rebuild the Collatz cycle consequences using the submission accepted by the official checker."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("project", type=Path, help="built pinned formal-conjectures project, with registered reduction modules staged")
parser.add_argument("submission", type=Path, help="single Lean proof from PR 244774 at commit 2b91ec65596738f36eec7848b16f7e4605d2efeb")
args = parser.parse_args()
project = args.project.resolve()
root = Path(__file__).resolve().parent
proof = args.submission.read_bytes()
blob = hashlib.sha1(b"blob " + str(len(proof)).encode() + b"\0" + proof).hexdigest()
if blob != "cac4ff156a1bb5a661507f5c56ee51a80f2160c5":
    raise SystemExit("Unexpected proof file")
lean = subprocess.check_output(["elan", "which", "lean"], cwd=project, text=True).strip()
paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True).strip()
with tempfile.TemporaryDirectory(prefix="collatz-cycle-waves-") as directory:
    build = Path(directory)
    (build / "Gap.lean").write_bytes(proof)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(build), *(str((project / p).resolve()) for p in paths.split(os.pathsep))])
    for name in ("Gap", "Prefix", "Cycle", "TwoWaves", "WaveTrace"):
        print(name, flush=True)
        subprocess.run([lean, "-o", str(build / (name + ".olean")), name + ".lean"],
                       cwd=build if name == "Gap" else root, env=env, check=True)
