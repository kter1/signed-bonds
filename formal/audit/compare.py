"""Optional value-by-value comparison with the pinned release. No network required."""
from pathlib import Path
import hashlib
import os
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT=Path(__file__).resolve().parents[1]
PROOF="1a39d8c8ff7e042f454321d8e2eef017784e53333d46a6c8a6903a3beac0cf77"

def need(ok, why):
    if not ok:
        raise RuntimeError(why)

def original(src):
    if src.suffix == ".zip":
        with ZipFile(src) as z:
            data=z.read("signed-bonds-1.0.0/verification/coefficients.py")
    else:
        data=src.read_bytes()
    need(hashlib.sha256(data).hexdigest()==PROOF, "unexpected proof program digest")
    ns={"__name__": "archived_coefficients"}
    exec(compile(data,"coefficients.py","exec"),ns)
    return ns

def compare(stream, py):
    counts={k:0 for k in "ETPDL"}
    def check(tag, values, n, b=0):
        fields=stream.readline().split()
        need(fields and fields[0]==tag, f"missing row {tag}, n={n}, b={b}")
        got=list(map(int,fields[1:]))
        need(got==values, f"{tag} disagrees at n={n}, b={b}")
        counts[tag]+=len(got)
    rows=py["eulerian"](127)
    corrections={b:iter(py["corrections"](rows,b)) for b in range(1,125)}
    from math import factorial
    for n in range(4,128):
        check("E",rows[n],n)
        for b in range(1,n-2):
            c,t=next(corrections[b])
            need(b+c+1==n, "unexpected parameter order")
            check("T",t,n,b)
            if 3<=c<=b+2:
                p=[e-2*(v//factorial(c+1)) for e,v in zip(rows[n],t)]
                check("P",p,n,b)
                if n>=10:
                    check("D",[py["loss_bound"](n,b,k) for k in range(1,n-1)],n,b)
                else:
                    check("L",[py["inner_count"](b,c-1,m) for m in range(n)],n,b)
        if n in (9,32,64,96,127):
            print(f"PASS through n={n}",flush=True)
    need(stream.read()=="","unexpected extra readout")
    need(counts["D"]==323497 and counts["L"]==68 and counts["T"]==666500, "coverage mismatch")
    print("Equal entries",counts)

def main(src):
    py=original(src)
    with tempfile.TemporaryDirectory() as tmp:
        base=Path(tmp)
        (base/"BondCheck").mkdir()
        env=dict(os.environ,LEAN_PATH=str(base))
        for module in ("Rows","Small"):
            path="BondCheck/"+module
            subprocess.run(["lean","-j1","-o",str(base/(path+".olean")),path+".lean"],
                           env=env,cwd=ROOT,check=True)
        with subprocess.Popen(["lean","-j1","--run","audit/Export.lean"],cwd=ROOT,
                              env=env,stdout=subprocess.PIPE,text=True) as p:
            try:
                compare(p.stdout,py)
            except BaseException:
                p.terminate()
                raise
            need(p.wait()==0, "Lean readout failed")

if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("usage: python3 -I -B audit/compare.py path/to/signed-bonds-1.0.0.zip")
    main(Path(sys.argv[1]))
