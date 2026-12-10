"""Rebuild all Lean proofs against the original registered statement."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
statement = Path(sys.argv[1]) if len(sys.argv) > 1 else here.parents[1] / "statements/oeis-a226625.lean"
source = statement.read_bytes()
header = b"blob " + str(len(source)).encode() + b"\0"
if hashlib.sha1(header + source).hexdigest() != "99c1be7a6eaa1ef3a7d4a2061e62f1b3ea6ca158":
    sys.exit("The registered primitive cycle statement has changed.")

with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    mod = "OMAStatements/S_oeis_a226625"
    registered = (root / mod).with_suffix(".lean")
    registered.parent.mkdir()
    registered.write_bytes(source)
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([work, lake_path]))
    for name in [mod, "Block"]:
        src = (root / name).with_suffix(".lean")
        if name != mod:
            shutil.copyfile(here / (name + ".lean"), src)
        print("Checking", name, flush=True)
        out = subprocess.check_output(["lean", "-R", work, "-o", src.with_suffix(".olean"), src],
                                      env=env, text=True)
        print(out, end="")
        if name != mod:
            allowed = {"propext", "Classical.choice", "Quot.sound"}
            audits = [line for line in out.splitlines() if "axiom" in line]
            def safe(line):
                return ("does not depend on any axioms" in line or
                        line.endswith("]") and set(line.rsplit("[", 1)[1][:-1].split(", ")) <= allowed)
            if len(audits) != 4 or not all(map(safe, audits)):
                sys.exit("Unexpected axiom audit in " + name)
