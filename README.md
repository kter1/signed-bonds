# Strict log-concavity for signed bond polytopes of complements of star forests

**kter1 · Verification software v1.1.0 · [Preprint v1.0.0](https://github.com/kter1/signed-bonds/releases/tag/v1.0.0) dated 19 December 2026**

[Manuscript](paper/signed-bonds.pdf) · [LaTeX source](paper/signed-bonds.tex) · [Lean proofs](formal/README.md) · [Python guide](verification/guide.pdf) · [Citation](CITATION.cff) · [Licenses](LICENSE.md)

For every connected simple graph on at least two vertices whose complement is a star forest, the signed bond polytope has a positive and strictly log-concave Ehrhart numerator. The signed bonds are the circuits of the cographic oriented matroid. The paper proves this special case of [Escobar and McWhirter, Conjecture 3.11](https://arxiv.org/html/2501.00108v2#S3.SS4).

## What v1.1.0 adds

The [Lean 4 supplement](formal/README.md) proves the finite coefficient statements from the series definitions. The manuscript, Python calculations and their reference outputs are unchanged from [v1.0.0](https://github.com/kter1/signed-bonds/tree/v1.0.0).

* [Proposition 4](formal/BondCheck/Proposition4.lean) proves positivity and strict log-concavity for the corrected Eulerian polynomial for every admissible list at orders 4–127. The list may be empty or contain repetitions.
* For Proposition 6, [the two-star theorem](formal/BondCheck/Bounds.lean) proves the coefficient implication through order 127 assuming the stated endpoint values and geometric bounds.
* [The finite checks](formal/BondCheck/Result.lean) cover the 1,625,547 strict comparisons below and the numerical starting inequalities for the large-order arguments.

**Theorem 1 remains a computer-assisted proof.** The graph and polytope constructions, the derivation of the counting formulas and geometric bounds, the identification of the inner counts with lattice points, and the analytic arguments for orders 128 and above require mathematical review.

## Reproduce the Lean checks

Extract `signed-bonds-1.1.0.zip` or check out the `v1.1.0` tag. From the root, use Git, Elan and Python 3.10 or later. The two manifests cover the original package and the Lean supplement separately. On Linux, `sha256sum -c SHA256SUMS` also works.

```sh
shasum -a 256 -c SHA256SUMS
cd formal
shasum -a 256 -c SHA256SUMS
lake exe cache get
python3 -B verify.py --with-weights
```

The first setup downloads the pinned Lean 4.31.0 toolchain and compiled dependencies. The driver rebuilds and replays 47 project modules, audits the axioms of 15 claims and tests two false statements. The flag includes the optional tuple-count proofs. Use `--jobs 1` on machines with 8 GB of memory.

For a separate value-by-value comparison, run `python3 -I -B audit/compare.py ../verification/coefficients.py` from `formal/`. It checks the published Python program's digest before executing it. The Lean proofs do not depend on this comparison. The [standalone supplement instructions](formal/README.md) explain how to use the original v1.0.0 archive instead.

## Reproduce the Python checks

From the top-level directory of the full package, run the following command with Python 3.10 or later.

```sh
python3 -B verify.py
```

The verifier checks the SHA-256 manifest, runs the required proof program in a fresh interpreter with assertions enabled, and compares its output with [the reference transcript](verification/expected/coefficients.txt). A successful run exits with status zero and reports **1,625,547 strict comparisons**. Python's standard library is sufficient. No installation, network, external solver or precomputed coefficient file is needed.

Allow roughly ten seconds for the required calculation and a few minutes for the full suite. Times depend on the computer and Python version. To repeat the calculation and run the three supplementary checks as well, use

```sh
python3 -B verify.py --all
```

For a file check alone use `python3 -B verify.py --integrity-only`. The manifest checks the bytes of the listed files against this edition. It does not authenticate the sender. If you edit the paper or programs, retain an unmodified copy for comparison. To run the proof after edits without checking the archived files, invoke `python3 -B verification/coefficients.py` directly. Do not use Python's `-O` or `-OO` flags for a direct run. The verification driver disables inherited optimization settings for its child processes.

## What the proof uses

The paper derives the formulas and analytic estimates. Its original computational proof uses [coefficients.py](verification/coefficients.py) alone. All mathematical decisions use integers or rational numbers. The Python check relies on that implementation and interpreter. The Lean proof establishes the finite statements separately by kernel reduction.

| Paper | Code | Scope | Strict comparisons |
|---|---|---|---:|
| Sections 3 and 5.1, (6) | `check_finite` | 7,750 rows, orders 4–127, both directions | 1,302,000 |
| Sections 4 and 5.1, (14) | `check_finite` | 3,835 rows, orders 10–127 | 323,497 |
| Sections 4 and 5.2, (12) | `check_small` and `inner_count` | Nine inner polytopes, orders 5–9 | 50 |

The total excludes support, positivity and divisibility tests, the 247 short-identity checks and the numerical bounds in `check_constants`. The analytic proofs deal with the unbounded ranges. The nine rows in Section 5.3 are lower bounds from the inner polytopes. They need not equal the two-star graph numerators.

The following table locates the rational checks in `check_constants`. The corresponding inequalities appear in the indicated sections of the manuscript.

| Section | Numerical checks |
|---|---|
| 3.3 | At order 128, bound the correction by 0.34 and the inverse squared Eulerian ratio at the ends by 0.412, below 0.66 squared. |
| 3.4 | At `h = 12`, check the two bounds for `c = 2, 3` against 1 and 0.952, respectively. |
| 3.5 | For `h < 2c` check `c = 7, 8` at order 128 and the bound starting at `c = 9`. For `h >= 2c` check the product and factorial estimates at `c = 4, 5`. |
| 4.3 | Check (16) at order 128 for all 63 starting indices, both ranges of successive ratios, the binomial constant, the order 129 estimate and both final tail ratios. |

## Supplementary checks

| Program | Independent calculation | Reference |
|---|---|---|
| [recount.py](verification/audit/recount.py) | Reconstructs the uncut series and the corrections from (4) by finite differences. Checks the primary arrays, the bounds and the cases of orders 128 through 131. | [Output](verification/expected/recount.txt) |
| [inner_polar.py](verification/audit/inner_polar.py) | Constructs polars from binary corners, checks 656 facets against the projected inequalities, and slices in an anchored lattice. Compares all 68 dilation counts with the shift calculation. | [Output](verification/expected/inner_polar.txt) |
| [check_hulls.py](verification/check_hulls.py) | Generates signed bonds by testing both sides of each cut for connectivity, then computes polar vertices and lattice counts. | [Output](verification/expected/check_hulls.txt) |

The graph calculation covers all connected complements of star forests on three through eight vertices, one graph per list of star sizes, plus five boundary graphs on nine vertices. In 47 graphs it checks 240 dilation counts against the formulas. On the remaining 15 graphs it checks six full small numerators and 18 central comparisons for nine larger examples. On eight and nine vertices only the indicated prefixes are computed. A row marked `boundary` lies outside the additive formula.

The polar calculation also checks the loss bound in Lemma 7 at all 50 interior indices of the nine small inner polytopes. The proof uses their exact coefficients at those orders.

For each of the 36 graphs with fully computed numerators at orders 3 through 7, `check_hulls.py` divides out all factors of `1+t` and certifies the remaining roots by sign changes on the negative rational grid in Section 5.3. The check uses no partial rows and makes no claim about real-rootedness in larger orders.

In `--all` mode the driver checks the printed proof program digest, the coverage ranges, counts and total, the nine inner rows, and both the predicted and actual six-vertex numerators against the LaTeX source. The table check assumes one row per line in the source. It checks the PDF by its SHA-256 digest only. All four programs compute their results afresh. Reference transcripts are used only to compare output. Decimal ratios in the audit transcripts summarize strict integer comparisons. The supplemental implementations share the same development history as the proof program.

Two useful tests of the implementation are the graph with missing stars of sizes 2 and 1 on six vertices, where adding the two separate corrections fails, and the example in Section 5.2 with a unique fractional shift of 2/3. The audit checks both.

## Typeset the manuscript

The single LaTeX file contains its bibliography. The supplied PDF was built with Tectonic 0.17.0. If Tectonic is installed, build in a separate directory to preserve the checksummed copy.

```sh
mkdir -p build
tectonic --untrusted --outdir build paper/signed-bonds.tex
```

The first typesetting run may download TeX resources. Once cached, add `-C` for offline compilation. Typesetting is optional. Different TeX distributions can change the PDF bytes and page breaks.

## Rebuild the one-page guide

The optional [guide source](verification/guide.py) uses ReportLab 4.4.9 for typesetting. The verifier never imports it. With ReportLab available, run the following from the archive root to write `build/guide.pdf`.

```sh
python3 -B verification/guide.py
```

## Attribution and status

The Python programs and Lean proofs are licensed under [MIT](LICENSES/MIT.txt). The preprint, documentation and verification results are licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). See [Licenses](LICENSE.md) for file coverage and suggested attribution.

This preprint has not undergone peer review. Its main theorem covers the star-forest case of the conjecture. The manuscript describes the use of AI in developing the arguments, implementing the checks and preparing the text.

The source cites the earlier complete-graph result, the independent-groups theorem for forbidden vertices, and [Q3678, sections A1–A4](https://github.com/10m-u/open-problems-catalog/blob/ca8d4d44ba3db527f19f28928c240168f545ecfe/solutions/b3-all-targets-2026-10-13/oriented-matroids/Q3678-ATTEMPTS.md) for the triangular-face obstruction in another family, the use of anchored potentials, the five-vertex examples and the opposite pair of vertices lost upon deleting one edge.
