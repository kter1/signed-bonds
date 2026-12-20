"""Run the optional combinatorial weight proofs with Lean core alone."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
with tempfile.TemporaryDirectory() as directory:
    build = Path(directory)
    env = dict(os.environ, LEAN_PATH=directory, LEAN_NUM_THREADS="1")
    def run(*args):
        p = subprocess.run(["lean","-j1","-s","131072",*args],cwd=root,env=env,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if p.returncode != 0 or re.search(r"error:|warning:|sorryAx",p.stdout):
            raise SystemExit(p.stdout or "Lean exited without output")
        return p.stdout
    for name in ("BondCheck.Rows","BondCheck.Small","audit.Weights"):
        path = name.replace(".","/")
        output = build/(path+".olean")
        output.parent.mkdir(exist_ok=True)
        result = run("-o",str(output),path+".lean")
        if name == "audit.Weights":
            for key in ("withZero_correct","outside_counts"):
                match = re.search(r"'BondCheck.Weights\."+key+
                                  r"' depends on axioms:\s*\[([^\]]*)\]",result)
                if not match or not {x.strip() for x in match[1].split(",")} <= {
                        "Classical.choice","Quot.sound","propext"}:
                    raise SystemExit("Unexpected axiom audit for "+key)
            print(result.strip(),flush=True)
        replay = build/"Replay.lean"
        replay.write_text("import LeanChecker\n#eval replayFromImports `"+name+"\n")
        run(str(replay))
        print("PASS build and replay",name,flush=True)
