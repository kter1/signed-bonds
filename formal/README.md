# Signed bond polytopes in Lean 4

**kter1 · research supplement for [preprint v1.0.0](https://github.com/kter1/signed-bonds/releases/tag/v1.0.0)**

[Main theorem](BondCheck/Proposition4.lean) · [Two-star bounds](BondCheck/Bounds.lean) · [Finite verification](BondCheck/Result.lean) · [Small counts](SMALL.md)

## What is proved

For every integer $4\le n\le127$ and every list of positive integers $b_i$ with $b_i+3\le n$ and $\sum_i(b_i+1)\le n$, put $c_i=n-1-b_i$. The theorem `BondCheck.proposition4` proves that

$$
H(t)=A_n(t)-2\sum_i R_{b_i,c_i}(t)
$$

has positive coefficients $H_0,\ldots,H_{n-1}$, vanishes in degrees $k\ge n$, and satisfies $H_{k-1}H_{k+1}<H_k^2$ for $1\le k\le n-2$. The quantifier over lists includes the empty list and repetitions. No geometric separation condition is used in this statement.

The definitions refer to the series in equation (2) of the paper. Multiplication by $t$ is a shift of coefficients, and multiplication by $(1-t)^d$ is $d$ iterations of backward differencing. The Eulerian polynomial is specified by $(1-t)^{n+1}\sum_{m\ge0}(m+1)^nt^m$. The proof connects these definitions to the computed rows. The separate combinatorial interpretation in terms of permutation descents is unnecessary here.

For the two-star case, `BondCheck.interval_strict` gives the implication used in Proposition 6 through order 127. Its input is a rational coefficient sequence with the stated endpoint, upper and lower bounds. It proves positivity and strict log-concavity on indices $0,\ldots,n-1$ from those hypotheses. Values at $k\ge n$ are unconstrained. In the application to a lattice polytope, Ehrhart theory supplies the degree bound separately.

**Scope.** Theorem 1 for signed bond polytopes remains a computer-assisted mathematical proof. The passage from graphs to polytopes, geometric counting formulas, identification of the inner and outer bounds with actual Ehrhart coefficients, and analytic arguments for $n\ge128$ are outside this formalization. The finite starting inequalities for those analytic arguments are included. No peer review is claimed.

## Reproduce

Use Git, Elan and Python 3.10 or newer. Run the following from the directory containing this README. To check file integrity before executing any code, run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`. This separate check compares files with the included [manifest](SHA256SUMS). It does not authenticate the sender.

Lean 4.31.0 and the dependency revisions are pinned. The first command obtains Mathlib's compiled dependencies and requires network access on a new machine.

```sh
lake exe cache get
python3 -B verify.py
```

**Memory.** The default is two workers. On a machine with 8 GB of RAM, start with `--jobs 1`. A reviewer reported that a four-worker run exhausted memory on an 8 GB Linux machine. The worker count affects concurrency only.

The driver checks dependency revisions, verifies the generated interval files, compiles the project into an empty temporary directory, replays every main module with LeanChecker, audits the axioms of the exposed theorems and tests two deliberately false claims. It writes `.lake/verification.json` on success. The faster `--build-only` option omits the second replay and writes a different report. The driver does not use a previously compiled copy of the local proof modules.

To include the [optional tuple proofs](#optional-proofs-of-the-tuple-counts) in the same run, use `python3 -B verify.py --with-weights`. This runs the weight check after the main replay and records its log and source digest in the report. It can be combined with `--jobs 1`. The Python comparison below remains separate.

The proof uses kernel reduction via `decide +kernel`. It contains no `sorry`, project axioms or `native_decide`. The permitted standard Lean axioms are `propext`, `Classical.choice` and `Quot.sound`. Replay checks the project's declarations again with Lean's own kernel and the installed imports. The proof terms do not depend on Python output or an external solver.

## What to inspect

| Question | Source |
|---|---|
| Are the displayed series the ones being checked? | [Series](BondCheck/Series.lean) and [Correction](BondCheck/Correction.lean) prove the Eulerian and correction recurrences and support bounds. |
| Why do integer comparisons suffice? | [Rows](BondCheck/Rows.lean) gives the computations. [Sound](BondCheck/Sound.lean) extracts statements at every valid index and removes the integer scaling. |
| Why does the statement hold for every list? | [Mixing](BondCheck/Mixing.lean) proves closure of the two inequalities under positive scaling and addition, then inducts over the list and its unused budget. |
| How are omitted rows excluded? | [Coverage](BondCheck/Coverage.lean) joins consecutive half-open intervals. [AllRows](BondCheck/AllRows.lean) proves the quantified theorem for all admissible pairs. [generate.py](generate.py) splits the work without providing any numerical answers. |
| Do the base cases and thresholds hold? | [Extras](BondCheck/Extras.lean) checks the Eulerian rows and both short formulas in (9). [Constants](BondCheck/Constants.lean) treats the rational inequalities and all 63 starts in (16). |
| How are fractional shifts handled? | [Shift](BondCheck/Shift.lean) proves the scaled endpoint equivalence, reduction to a threshold, and the unique $2/3$ example. [Small](BondCheck/Small.lean) and [Inner](BondCheck/Inner.lean) give the grouped count and checked tables. |

The reduction for a single star uses $e_k=[t^k]A_n$ and the integer row $v$ of Section 5.1. After cancelling positive Eulerian coefficients the tests are

$$
v_{k-1}^2 e_{k+1}<v_k^2 e_{k-1},\qquad
v_{k+1}^2 e_{k-1}<v_k^2 e_{k+1}.
$$

The formal proof works directly with the two quadratic inequalities over the rationals. Cross multiplication gives the mixed term needed to add two admissible rows. This avoids choosing square roots in the proof of the mixing argument.

| Checked family | Orders | Parameter rows | Strict comparisons |
|---|---:|---:|---:|
| Both neighbor inequalities | 4–127 | 7,750 | 1,302,000 |
| Two-star loss estimate | 10–127 | 3,835 | 323,497 |
| Small inner polytopes | 5–9 | 9 | 50 |
| **Total** | | | **1,625,547** |

The count excludes positivity, divisibility, the 247 short identities and the auxiliary numerical thresholds. The theorem `finite_verification` collects the quantified calculations. In the small cases each proposed count is a theorem proved by reducing the grouping algorithm. The nine coefficient rows are then derived by a signed binomial transform. See [the derivation and its scope](SMALL.md).

## Optional proofs of the tuple counts

[Weights.lean](audit/Weights.lean) defines the ordered tuples by listing the possible values of each coordinate. It proves the formula for the first block with a required zero and both binomial counts for the outside block throughout the ranges used in the nine small cases. This check needs the pinned Lean toolchain and Python only.

```sh
python3 -I -B audit/weights.py
```

## Optional comparison with Python

Download the [original full package](https://github.com/kter1/signed-bonds/releases/download/v1.0.0/signed-bonds-1.0.0.zip). Supply its local path to this command.

```sh
python3 -I -B audit/compare.py /path/to/signed-bonds-1.0.0.zip
```

The comparison checks the exact SHA-256 digest of the published proof program before executing it. It compares the Eulerian, correction, outer, loss and small-dilation values one by one with an executable Lean readout. This optional test uses the compiler. The proof modules do not import the readout or consume its results.

## Recorded checks

The [full run](results/verification.json) took 645 seconds with four workers on an Apple silicon Mac using the pinned dependencies already installed. It included the optional weight check. It rebuilt and replayed 47 project modules. All 15 audited claims used only the standard axioms listed above. Lean rejected both an incorrect dilation count and a claim that equality satisfies the strict neighbor test. The report includes the SHA-256 digest of every main proof source. Timings vary by machine.

The [tuple proofs](results/weights.txt) passed their separate replay and axiom checks. The [comparison](results/compare.txt) matched 1,329,422 values, including all 68 small dilation counts. The reports are records of these runs. The verification commands recompute their results without reading the reports.

## Provenance

The preprint and Python calculation are preserved in [the tagged source](https://github.com/kter1/signed-bonds/tree/v1.0.0). OpenAI's ChatGPT and Codex assisted with the formalization, comparison code, proof checking and documentation. The preprint describes the earlier research assistance. A reader should check the statement and hypotheses against the paper even after successful kernel replay.

The version in the standalone archive's name identifies the manuscript it accompanies. This supplement was prepared separately after the preprint release. Please cite the [preprint](CITATION.cff) and identify the supplement by its ZIP digest when using that archive.

The Lean proofs and Python programs are licensed under MIT. The documentation and results are licensed under CC BY 4.0. See [Licenses](../LICENSE.md) for details.
