"""Rebuild in a temporary directory, from a configured Lean 4.33.1 mathlib project."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
statement = Path(sys.argv[1]) if len(sys.argv)>1 else here.parents[1]/"statements/oeis-a078466.lean"
source = statement.read_bytes()
blob = hashlib.sha1(b"blob "+str(len(source)).encode()+b"\x00"+source).hexdigest()
if blob != "9442650a3aaa2197e3abe42b5bccac30bfba57c0":
    sys.exit("The registered A078466 statement has changed.")
with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    mod = "OMAStatements/S_oeis_a078466"
    dest = (root/mod).with_suffix(".lean")
    dest.parent.mkdir()
    dest.write_bytes(source)
    env = os.environ.copy()
    lake_path = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],text=True).strip()
    env["LEAN_PATH"] = os.pathsep.join([work,lake_path])
    for name in [mod,"Prior","ReturnMatrix","Five","Classification","Height","Table","Result"]:
        src=(root/name).with_suffix(".lean")
        if name!=mod:
            shutil.copyfile(here/(name+".lean"),src)
        print("Checking", name, flush=True)
        subprocess.run(["lean","-R",work,"-o",src.with_suffix(".olean"),src],env=env,check=True)
