# Reproducing the paper

Start from a clean release. The root README gives the environment setup. Lean and Mathlib are pinned to v4.24.0 and the Python dependency versions are in [requirements.txt](../certificates/requirements.txt). A 64-bit machine, a C++17 compiler and Lean’s native toolchain are needed for the full run. The scripts assume the project layout is intact. They never need a hosted language model or the original optimizer.

## Full checks

1. Verify the [SHA-256 manifest](../SHA256SUMS) using `sha256sum -c SHA256SUMS` or `shasum -a 256 -c SHA256SUMS`. The manifest covers every tracked file except itself.
2. Install the dependencies as in the [README](../README.md). Run `bash verify-all.sh`. This includes the numerical suite, independent checks and clean proof compilation. The scripts run with Python assertions enabled.
3. The generated file certificates/rules.json should be byte-identical to the original. Run the manifest check again. Exact results, integer counts and residues must agree. Last printed digits of floating-point estimates may depend on the platform.
4. To isolate Lean, run `lake env bash check.sh` inside proof. The [formalization guide](../proof/README.md) distinguishes computed checks, conditional analytic results and theorems about the supplied data. In particular, run the script to include the native rank proof. The core Lake target omits the native rank proof and its dependent modules, including the ideal theorems.

## Reading the evidence

| Step | Implementation and scope |
|---|---|
| `bash reproduce.sh` | Run the original numerical suite, including C++ differentiation, exact symbolic reduction, two modular rank checks, Arb enclosures and experiments. |
| `bash verify-data.sh` | Regenerate the five original proof input tables and two [short-method certificates](short-methods.md) in a temporary directory. Compare every byte. |
| `python3 scripts/check_paper.py` | Check the historical archive and both manifests, tree labels, factorials, dimensions, determinant transcriptions and the 36 rounded W18 entries in the appendix. |
| `python3 scripts/check_boxes.py certificates` | Rebuild the classical tableau and its derivatives with integer intervals and exact rational bounds. Check all five active boxes, center residuals, dimensions, chain failures and ten real/imaginary stability intervals. A decimal approximate inverse is tested, then the inverse error is bounded via a geometric series. |
| `python3 scripts/check_experiments.py certificates` | Check all 28 printed oscillator errors and seven slopes using tableau evaluation at 75 digits. Recompute scalar errors and rotation errors using quaternions. |
| `python3 scripts/compare.py` | Prove that all five boxes violate a necessary identity for the direct splitting parametrization in the displayed order. |
| `python3 scripts/averaged13.py` | Use the v1 2N-S6 coefficients. Enclose a five-variable root and verify all 37 averaged conditions by rational rank 129. |
| `python3 scripts/shorter.py` | Enclose the sevenfold symmetric composition at 14 stages and verify all 37 conditions by rational rank 28. |
| `python3 scripts/yoshida486.py` | Evaluate 7,813 order residuals with 1,536-bit intervals and exclude order thirteen by the chain. [Lean](composition.md) independently proves the exact order by composition and interval arithmetic. |

The [environment](../evidence/environment.txt) and [local replay](../evidence/verification.log) document the verification. The log combines runs of the individual checks. See [additional Lean theorems](../evidence/extended-lean.log) for the analytic, stability and inductive-tree results. Additional output files in certificates give small reference transcripts.

The [post-release proofs](post-release.md) extend the archived result. See the [additional compiler output](../evidence/post-release.log), [short-method proofs](../evidence/short-lean.log), [composition proofs](../evidence/composition.log) and [GitHub verification runs](https://github.com/nicholasoxford/williamson-rk-polynomial-relations/actions).

## Which result is which?

The unreduced sequence has 1,322 triple and lift rows. Elimination produces 1,239 triangular rules. The retained dimensions are 1, 2, 4, 8, 17, 35, 76, 164, 362, 803 and 1,808. The [determinant witnesses](../proof/minors.txt) are computed modulo 1,000,003. The 905-stage point used for the last minor is chosen solely to test independence. The numerical check in rank.py uses the separate 602-stage input witness.csv through order ten.

Each coefficient box has a unique root when its inactive entries are fixed. The larger ambient solution sets at the five roots have respective local dimensions 0, 2, 0, 2 and 4. The largest absolute center residual across all trees and all five methods is below 1.4 × 10⁻⁸⁶. The existence argument requires the additional interval bounds. The stability endpoints are inner bounds. Neither those intervals nor the numerical experiments give a general performance ranking.

## Reading the polynomial reduction

In certificates/rules.json, children[i] is a list of child indices for tree i, retained lists the 1,808 generators, and rules contains 1,239 pairs [j,terms] in evaluation order. A term [a,b,m] means (a/b) times the product of coordinates indexed by m, with multiplicity. All denominators in this representation are 1, 2 or 4. For a smaller truncation, keep only the prefix of trees of interest and the rules with targets in that prefix. For example, use the following Python in the certificates directory with a dictionary of retained rational values.

```python
import json, math
from fractions import Fraction
from pathlib import Path

data = json.loads(Path("rules.json").read_text())
def reconstruct(retained_values, size=3047):
    z = dict(retained_values)
    for j, terms in data["rules"]:
        if j < size:
            z[j] = sum(Fraction(a, b) * math.prod(z[i] for i in m)
                       for a, b, m in terms)
    return [z[i] for i in range(size)]
```

The witness used for Table 3 is determined by audit.py and the recurrence in Section 5.2. It is independent of the 602-stage cross-check. Neither witness is an order-eleven solver.

## Solver coefficients

The five w*.json files store coefficient centers as exact decimal strings. Active indices refer to B followed by A with the first zero entry of A omitted. The common radius applies to active variables only. Inactive entries are fixed at their stored values. Stability verification encloses the larger box that varies all entries except the fixed first A. Exact roots within the specified boxes have the stated orders. Rounded centers are numerical approximations.

For an autonomous step, initialize v to zero. For successive pairs a,b from the A and B arrays, compute v = a*v + h*f(y) and then y = y + b*v. Reset v each step. For a nonautonomous equation, append the time coordinate with derivative one. See test.py and work.py for runnable examples. The package verifies the final coefficient tables without needing the original optimization runs.
