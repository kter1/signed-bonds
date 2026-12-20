#!/usr/bin/env python3
"""Rebuild and kernel-replay the signed-bonds supplement. Python 3.10+."""
from __future__ import annotations
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import generate

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CLAIMS = ("proposition4", "row_valid", "extras", "small_valid", "inner_exact",
          "large_bounds", "small_bounds", "interval_strict", "thresholds", "tail128",
          "shift_criterion", "real_endpoint", "unique_fractional", "totals", "finite_verification")
SOURCE_PIN = "fabf563a7c95a166b8d7b6efca11c8b4dc9d911f"

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def shell(cmd, env, cwd=ROOT, checked=False):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode or (checked and re.search(r'warning:|error:|sorryAx|^⚠', p.stdout, re.M)):
        raise RuntimeError(f"{cmd[0]} failed ({p.returncode})\n{p.stdout[-5000:]}")
    return p.stdout.strip()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def setup():
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env.pop("LEAN_PATH", None)
    version = shell(["lean", "--version"],env)
    need("version 4.31.0" in version and
         (ROOT/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.31.0", version)
    manifest = json.loads((ROOT/"lake-manifest.json").read_text())
    pins = {}
    paths = []
    for pkg in manifest["packages"]:
        dep = ROOT/manifest["packagesDir"]/pkg["name"]
        need((dep/".git").exists(), "Missing dependencies. Run lake exe cache get first.")
        sha = shell(["git","rev-parse","HEAD"],env,dep)
        need(sha==pkg["rev"], f"unexpected revision of {pkg['name']}")
        need(not shell(["git","status","--porcelain","--untracked-files=no"],env,dep),
             f"modified dependency {pkg['name']}")
        pins[pkg["name"]] = sha
        paths.append(str((dep/".lake"/"build"/"lib"/"lean").resolve()))
    need(pins["mathlib"]==SOURCE_PIN,"Mathlib revision mismatch")
    return env,paths,version,pins

def sources():
    generate.check()
    paths = sorted((ROOT/"BondCheck").rglob("*.lean")) + [ROOT/"BondCheck.lean"]
    for p in paths:
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by)\b",
                           p.read_text(encoding="utf-8")), f"disallowed shortcut in {p.name}")
    return {str(p.relative_to(ROOT)):digest(p) for p in paths}

def run(args):
    start = time.monotonic()
    env,paths,version,pins = setup()
    before = sources()
    stages = [["Rows"],["Coverage","Sound","Small"],
              sorted("Batches."+p.stem for p in (ROOT/"BondCheck/Batches").glob("B*.lean")),
              ["AllRows","Extras","Inner"],["Series","Constants","Mixing"],
              ["Correction","Shift"],["Proposition4"],["Bounds"],["Result"]]
    groups = [["BondCheck."+s for s in stage] for stage in stages]+[["BondCheck"]]
    modules = [s for group in groups for s in group]
    need(sorted(m.replace('.','/')+'.lean' for m in modules)==sorted(before), "source set changed")
    measured = {}
    with tempfile.TemporaryDirectory(prefix='bond-check-', dir=ROOT/".lake") as temp:
        build = Path(temp)
        env["LEAN_PATH"] = os.pathsep.join([str(build),*paths])
        def worker(mod):
            rel = mod.replace(".","/")
            out = build/(rel+".olean")
            out.parent.mkdir(exist_ok=True,parents=True)
            t = time.monotonic()
            shell(["lean","-j1","-s","131072","-o",str(out),rel+".lean"],env,checked=True)
            build_time = time.monotonic()-t
            timings = {"build":round(build_time,2)}
            if not args.build_only:
                replay = build/("Replay_"+mod.replace(".","_")+".lean")
                replay.write_text("import LeanChecker\n#eval replayFromImports `"+mod+"\n")
                shell(["lean","-j1","-s","131072",str(replay)],env,checked=True)
                timings["replay"] = round(time.monotonic()-t-build_time,2)
            print(f"PASS {mod} {timings}",flush=True)
            return mod,timings
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for group in groups:
                measured.update(pool.map(worker,group))
        audit = build/"Audit.lean"
        audit.write_text("import BondCheck\n"+"".join(
            f"#print axioms BondCheck.{c}\n" for c in CLAIMS))
        out = shell(["lean","-j1",str(audit)],env,checked=True)
        axioms = {}
        for claim in CLAIMS:
            m=re.search(r"'BondCheck\."+claim+r"' depends on axioms:\s*\[([^\]]*)\]",out)
            if not m:
                need(f"'BondCheck.{claim}' does not depend on any axioms" in out,claim)
            found={s.strip() for s in m[1].split(",")} if m else set()
            need(found <= ALLOWED, f"unexpected axioms in {claim}: {found}")
            axioms[claim]=sorted(found)
        print(out,flush=True)
        for i,stmt in enumerate(("innerCount 1 2 1 = 24","neighbors (1, 1) (1, 1) (1, 1) = true")):
            fail = build/f"Negative{i}.lean"
            fail.write_text("import BondCheck.Inner\nopen BondCheck\nexample : "+stmt+
                            " := by decide +kernel\n")
            cp=subprocess.run(["lean","-j1",str(fail)],cwd=ROOT,env=env,stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT,text=True)
            need(cp.returncode==1 and "decide" in cp.stdout and "false" in cp.stdout.lower(),
                 f"failed negative control: {cp.stdout[-600:]}")
        need(sources()==before,"Lean sources changed during verification")
    result = {"status":"pass","lean":version,"dependencies":pins,"lean_sha256":before,
              "modules":measured,"replay":not args.build_only,"axioms":axioms,
              "negative_controls":2}
    if args.with_weights:
        weights = ROOT/"audit"/"Weights.lean"
        expected = digest(weights)
        log = shell([sys.executable, "-I", "-B", "audit/weights.py"], env)
        need(log.endswith("PASS build and replay audit.Weights"), "incomplete weight audit")
        need(digest(weights)==expected and sources()==before, "proof sources changed during weight checks")
        print(log, flush=True)
        result["weights"] = {"sha256":expected, "replay":True, "log":log.splitlines()}
    result["elapsed_seconds"] = round(time.monotonic()-start,2)
    outpath = ROOT/".lake"/("build-only.json" if args.build_only else "verification.json")
    outpath.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(f"PASS {len(modules)} modules, {len(axioms)} audited claims, two negative controls. {outpath.name}")

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--jobs",type=int,choices=range(1,5),default=2,
                    help="parallel workers (default 2, use 1 on low-memory systems)")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--build-only",action="store_true",help="omit the separate kernel replay")
    mode.add_argument("--with-weights",action="store_true",
                      help="also build, replay and audit the optional tuple-counting proofs")
    run(ap.parse_args())
