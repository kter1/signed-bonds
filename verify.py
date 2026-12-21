"""Reproduce the finite calculations with Python 3.10+ and the standard library."""

import argparse
import difflib
import hashlib
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CHECKS = ROOT / "verification"
JOBS = ("coefficients", "audit/recount", "audit/inner_polar", "check_hulls")
CONTENTS = {
    "README.md", "CITATION.cff", "verify.py",
    "LICENSE.md", "LICENSES/MIT.txt", "LICENSES/CC-BY-4.0.txt",
    "paper/signed-bonds.tex", "paper/signed-bonds.pdf",
    "verification/guide.pdf", "verification/guide.py",
    *("verification/" + job + ".py" for job in JOBS),
    *("verification/expected/" + Path(job).name + ".txt" for job in JOBS),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_manifest():
    entries = {}
    for line in (ROOT / "SHA256SUMS").read_text("ascii").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(match is not None, "Malformed SHA256SUMS entry")
        digest, name = match.groups()
        require(name in CONTENTS and name not in entries, "Unexpected or repeated entry: " + name)
        entries[name] = digest
    missing = CONTENTS.difference(entries)
    require(not missing, "Unlisted files: " + ", ".join(sorted(missing)))
    for name, digest in entries.items():
        path = ROOT / name
        require(path.is_file(), "Missing file: " + name)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest,
                "SHA-256 mismatch: " + name)
    print(f"PASS  Manifest matches all {len(entries)} listed files.", flush=True)


def report_fields(output, pattern):
    """Find one complete line in a fresh program transcript."""
    matches = re.findall("^" + pattern + "$", output, flags=re.MULTILINE)
    require(len(matches) == 1, "Missing or repeated report line: " + pattern)
    return matches[0]


def check_tables(proof, inner, graphs):
    """Compare with LaTeX source. The compiled PDF is covered by the manifest only."""
    paper = (ROOT / "paper" / "signed-bonds.tex").read_text("utf-8")
    digest = hashlib.sha256((CHECKS / "coefficients.py").read_bytes()).hexdigest()
    require(paper.count(r"\texttt{" + digest + "}") == 1, "Proof digest mismatch in LaTeX")
    # In this manuscript each tabular row occupies one line.
    tables = re.findall(r"\\begin\{tabular\}(.*?)\\end\{tabular\}", paper, re.DOTALL)
    cells = [tuple(field.strip() for field in line.strip()[:-2].split("&"))
             for table in tables for line in table.splitlines()
             if "&" in line and line.strip().endswith(r"\\")]

    def check_row(*fields):
        require(cells.count(fields) == 1, "LaTeX row mismatch: " + " & ".join(fields))

    rows = re.findall(r"^n=(\d+) a=(\d+) d=(\d+) facets=\d+ h\*=\[(.*?)\]$",
                      inner, flags=re.MULTILINE)
    require(len(rows) == 9, "Expected nine auxiliary polynomials")
    for n, a, d, data in rows:
        check_row(n, a, d, f"$({data.replace(' ', '')})$")

    one = report_fields(proof, r"n=(\d+)\.\.(\d+): (\d+) positive rows, \d+ interior indices, "
                               r"(\d+) strict comparisons, \d+ short identities")
    two = report_fields(proof, r"Two-star dilation test, n=(\d+)\.\.(\d+): (\d+) rows, "
                               r"(\d+) strict comparisons")
    lo, hi, count = report_fields(proof, r"Two-star inner polytope, n=(\d+)\.\.(\d+): "
                                         r"(\d+) strict comparisons")
    # The primary program reports the small comparison count. Count the rows
    # separately from the polar computation and check the number of indices.
    orders = [int(row[0]) for row in rows]
    require((min(orders), max(orders), sum(n-2 for n in orders)) ==
            (int(lo), int(hi), int(count)), "Inner coverage disagrees with proof")
    total = 0
    for label, (start, end, size, checks) in (
            (r"Normalized neighbors \eqref{eq:linear}", one),
            (r"Two-star estimate \eqref{eq:finite}", two),
            (r"Inner polytope \eqref{eq:inner}", (lo, hi, len(rows), count))):
        check_row(label, f"${start}$--${end}$", f"{int(size):,}", f"{int(checks):,}")
        total += int(checks)
    check_row("Total", "", "", f"{total:,}")

    predicted = report_fields(graphs, r"Prediction n=6 stars=\(2, 1\) h\*=\[(.*?)\]")
    actual = report_fields(graphs, r"boundary +n=6 stars=\(2, 1\).*h\*\[:6\]=\[(.*?)\]")
    check_row(r"Prediction from \eqref{eq:formula}", *predicted.split(", "))
    check_row("Actual numerator", *actual.split(", "))
    print("PASS  Proof digest, coverage, nine inner polynomials and both six-vertex rows match the LaTeX source.")


def run(job):
    script = CHECKS / (job + ".py")
    expected = (CHECKS / "expected" / (script.stem + ".txt")).read_text("ascii")
    print(f"RUN   {job}.py", flush=True)
    # Use a fresh interpreter without user site packages or optimization flags.
    res = subprocess.run([sys.executable, "-E", "-s", "-S", "-B", str(script)],
                         cwd=CHECKS, stdout=subprocess.PIPE, text=True, encoding="ascii")
    if res.returncode:
        print(res.stdout, end="", file=sys.stderr)
        raise ValueError(f"{job}.py exited with status {res.returncode}")
    if res.stdout != expected:
        diff = difflib.unified_diff(expected.splitlines(True), res.stdout.splitlines(True),
                                    "reference", "computed", n=2)
        raise ValueError(f"{job}.py output differs\n" + "".join(diff))
    if job == JOBS[0]:
        print(res.stdout, end="")
    print(f"PASS  {job}.py agrees with its reference output.", flush=True)
    return res.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--all", action="store_true",
                      help="run the proof calculation and all three additional checks")
    mode.add_argument("--integrity-only", action="store_true",
                      help="verify files only, without running the mathematics")
    args = parser.parse_args()
    require(sys.version_info >= (3, 10), "Python 3.10 or later is required")
    check_manifest()
    if args.integrity_only:
        return
    output = run(JOBS[0])
    for line in ("Equation (16): both ratio regimes, binomial constant and tail ratios passed",
                 "1302000 strict comparisons", "323497 strict comparisons",
                 "n=5..9: 50 strict comparisons"):
        require(line in output, "Proof coverage changed: " + line)
    print("PASS  Required finite proof: 1,625,547 strict comparisons.", flush=True)
    if args.all:
        run(JOBS[1])
        inner = run(JOBS[2])
        graphs = run(JOBS[3])
        require("Verified Lemma 7 at all 50 small interior indices" in inner,
                "Missing small-order loss checks")
        require("Certified negative real roots for 36 full graph numerators, n=3..7" in graphs,
                "Missing real-rootedness checks")
        check_tables(output, inner, graphs)
        print("PASS  All supplementary checks.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"FAIL  {exc}")
