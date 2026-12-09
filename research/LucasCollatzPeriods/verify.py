"""From a configured Left to Solve Lean project, run this script with gh available."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
repo = "lefttosolve2"
sources = [
    (repo, "aaa0367ae4272a30a06009a48f99ff3b397cb771", "OMAStatements/S_oeis_a399721"),
    (repo, "28974ce18f4952fa6eec18cfe719be694d09ac08", "OMAReductions/R_oeis_a399721_R2"),
    (repo, "961756c878cff3558ee31e9ec12aaf2d60b8ebce", "LucasBasin"),
    ("jh005479-sudo", "1fcc047bc53cd020e7af02380f2e33db0a8d07cb", "PriorLucas"),
]
query = """query($owner:String!,$oid:GitObjectID!){
  repository(owner:$owner,name:"open-math-agents"){object(oid:$oid){... on Blob{text}}}
}"""

with TemporaryDirectory() as tmp:
    root = Path(tmp)
    env = os.environ.copy()
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    env["LEAN_PATH"] = os.pathsep.join([tmp, lake_path])
    for owner, oid, module in sources:
        args = ["gh","api","graphql","-f","query="+query,"-f","owner="+owner,"-f","oid="+oid]
        result = json.loads(subprocess.check_output(args))
        content = result["data"]["repository"]["object"]["text"].encode()
        digest = hashlib.sha1(b"blob "+str(len(content)).encode()+b"\x00"+content).hexdigest()
        if digest != oid:
            raise RuntimeError("Source mismatch for "+module)
        if module == "PriorLucas":
            content = content.split(b"theorem pathwise_multiplier_estimate")[0].rstrip()
            if content.endswith(b"-/"):
                content = content.rsplit(b"/--",1)[0].rstrip()
            content += b"\nend ParallelLucasCollatz\n"
        path = (root/module).with_suffix(".lean")
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(content)
    for module in ["Period", "BasinPeriod"]:
        shutil.copyfile(here/(module+".lean"),root/(module+".lean"))
    for module in [entry[2] for entry in sources]+["Period","BasinPeriod"]:
        src = (root/module).with_suffix(".lean")
        subprocess.run(["lean","-R",tmp,"-o",src.with_suffix(".olean"),src],env=env,check=True)
