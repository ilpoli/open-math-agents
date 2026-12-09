"""Rebuild all Lean proofs against the original registered statement."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
statement = Path(sys.argv[1]) if len(sys.argv) > 1 else here.parents[1] / "statements/arxiv-2006.11634.lean"
source = statement.read_bytes()
header = b"blob " + str(len(source)).encode() + b"\0"
if hashlib.sha1(header + source).hexdigest() != "cf0727734adacb8c35224431bbeeab53cc1f2c00":
    sys.exit("The registered fractional Collatz statement has changed.")

with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    mod = "OMAStatements/S_arxiv_2006_11634"
    registered = (root / mod).with_suffix(".lean")
    registered.parent.mkdir()
    registered.write_bytes(source)
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([work, lake_path]))
    for name in [mod, "Words", "Descent", "Periods"]:
        src = (root / name).with_suffix(".lean")
        if name != mod:
            shutil.copyfile(here / (name + ".lean"), src)
        print("Checking", name, flush=True)
        out = subprocess.check_output(["lean", "-R", work, "-o", src.with_suffix(".olean"), src],
                                      env=env, text=True)
        print(out, end="")
        if name != mod:
            audits = [line for line in out.splitlines() if "depends on axioms" in line]
            if not audits or any(not line.endswith("[propext, Classical.choice, Quot.sound]") for line in audits):
                sys.exit("Unexpected axiom audit in " + name)
