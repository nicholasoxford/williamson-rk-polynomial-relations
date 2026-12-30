# Polynomial relations among Williamson Runge–Kutta weights through order eleven

**Nicholas Oxford** · [ORCID](https://orcid.org/0009-0002-1234-468X) · 29 December 2026 · Preprint v1.0.0

[Paper (PDF)](paper/Williamson.pdf) · [LaTeX](paper/Williamson.tex) · [Hexagon](https://hexagonmath.org/2612.11612v1) · [Archived release](https://doi.org/10.5281/zenodo.25770052) · [Lean proofs](proof/) · [Literature review](docs/prior-art.md) · [Verification guide](docs/verification.md)

The [v1.0.0 release](https://github.com/nicholasoxford/williamson-rk-polynomial-relations/releases/tag/v1.0.0) preserves the preprint and its original verification. The [subsequent Lean proofs](docs/post-release.md) on this branch also verify the ideal of relations and sharp generic rank thresholds through order eleven, the [13- and 14-stage examples](docs/short-methods.md), the [full tree criterion at arbitrary order and the 486-stage construction](docs/composition.md).

How many classical elementary weights can vary independently when the coefficients and stage count of Williamson’s two-register recurrence are unrestricted? Through order eleven the 3,047 weights generate a polynomial algebra over the rationals on **1,808 retained weights**. The supplement gives all 1,239 reconstruction rules. For each truncation an explicit minor attains full row rank at the first stage count allowed by dimension.

| Order through | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Trees | 1 | 2 | 4 | 8 | 17 | 37 | 85 | 200 | 486 | 1,205 | 3,047 |
| Generators | 1 | 2 | 4 | 8 | 17 | 35 | 76 | 164 | 362 | 803 | 1,808 |
| First stage count with full generic rank | 1 | 2 | 3 | 5 | 9 | 18 | 39 | 83 | 182 | 402 | 905 |

## Order versus rank

At order six, trees 30 and 32 in the zero-based enumeration follow from the other 35 conditions. The 18-stage example meets the target with an invertible 35-by-35 Jacobian. We enclose five regular solutions in total, of order five at 9 and 10 stages and order six at 18, 19 and 20 stages. The proofs use boxes of radius 10⁻⁴² in the active coordinates. Use the full [coefficient strings](certificates/) for reproduction. The printed decimals approximate the roots.

**A method can attain an order with fewer stages than are required for full row rank.** Section 7 verifies 13- and 14-stage sixth-order examples from earlier splitting constructions. See [Blanes and Escorihuela-Tomàs, v1, p. 4](https://arxiv.org/pdf/2604.03457v1#page=4) for 2N-S6 and [v2, p. 5](https://arxiv.org/pdf/2604.03457v2#page=5) for a different example. The alternating identity also has antecedents, described in Section 3.1. We make no claim of priority for these ingredients, of absolute stage minimality or of an all-order algebra presentation.

## Reproduce the results

Use 64-bit Linux or macOS with Python 3.12, Bash, Git, a C++17 compiler and [elan](https://github.com/leanprover/elan). From this directory run

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r certificates/requirements.txt
(cd proof && lake exe cache get)
bash verify-all.sh
```

The first dependency download is several gigabytes. The verifier regenerates the reduction, compares the five original Lean inputs and two additional certificates byte for byte, checks rank, root and stability certificates, reruns the experiments and compiles the Lean proofs into a new temporary directory. It builds a native library directly from the Lean rank computation. The 1,808-row case takes several minutes and can run silently. See [individual commands, data formats and expected outputs](docs/verification.md).

A quick independent check needs only Python’s standard library.

```sh
python3 scripts/check_boxes.py certificates
```

Rebuild the self-contained manuscript with two passes of `pdflatex Williamson.tex` from the paper directory, with the TeX Live packages listed in the source.

## What is machine checked?

- [Enumeration.lean](proof/Enumeration.lean) proves target equivalence for all inductively defined rooted trees up to each cutoff. [Polynomials.lean](proof/Polynomials.lean) constructs the recovery expressions.
- [RankAlgebra.lean](proof/RankAlgebra.lean) identifies the algebra of output functions with a polynomial ring. The [rank proof](docs/rank-verification.md) connects modular arithmetic, a strict real derivative and the inverse function theorem.
- [TreeAlgebra.lean](proof/TreeAlgebra.lean) gives the polynomial ring isomorphism directly for the inductive tree type.
- [RegularRoots.lean](proof/RegularRoots.lean) proves existence and uniqueness with the inactive entries fixed, invertibility throughout each active box and local coordinates in the full parameter space. See [the analytic proof](docs/box-verification.md).
- [TreeRoots.lean](proof/TreeRoots.lean) combines all tree targets through the stated order, failure at the next order and the real and imaginary stability intervals of the actual scalar recurrence. [The numerical audit](docs/numerical-audit.md) explains the independent checks.
- [ClassicalOrder.lean](proof/ClassicalOrder.lean) proves the two-sided one-step norm bound for arbitrary finite-dimensional real autonomous systems with a sufficiently differentiable field. It also proves that each certified root fails at the next order.
- [RawIdeal.lean](proof/RawIdeal.lean) proves that the checked triples and lifts generate all universal rational polynomial relations at each cutoff. [StageRank.lean](proof/StageRank.lean) proves optimal stage counts for generic full rank.
- [DirectShear.lean](proof/DirectShear.lean) excludes the direct and averaged shear parametrizations throughout the five active cubes in the stated stage order.
- [ShortOrder.lean](proof/ShortOrder.lean) and [ShortFamilies.lean](proof/ShortFamilies.lean) prove exact classical order six for real solutions in the two cited families at 13 and 14 stages.
- [GeneralOrder.lean](proof/GeneralOrder.lean) proves the classical one-step criterion with the full set of tree conditions at any finite order. The polynomial reduction still has cutoff eleven.
- [Yoshida.lean](proof/Yoshida.lean) proves order at least 2(k+1) with 2·3^k stages, exact order twelve at 486 stages and attainment of the order-eleven target at 905 stages. [PaddingRank.lean](proof/PaddingRank.lean) bounds the rank at this particular padded solution by 972. Existence of a full-rank solution at that target remains open.

The experimental comparisons use separate numerical checks. The real root proofs use uniform upper bounds of 10⁻⁸⁴ for the center correction and 10⁻²⁷ for the derivative error. The sharper bounds in the paper use independent validated calculations.

Finite proofs using `native_decide` trust Lean’s compiler and the native toolchain. The [proof guide](proof/README.md) details dependencies. OpenAI ChatGPT and Codex contributed substantially to mathematical reasoning, searches, implementation, verification and writing under Nicholas Oxford’s direction. Human review is partial. This preprint is offered for independent review.

## Citation and licensing

Please cite [the archived version](https://doi.org/10.5281/zenodo.25770052) or the exact revision used. See [CITATION.cff](CITATION.cff). Original software and proof sources are distributed under [Apache 2.0](LICENSE). The manuscript and accompanying research data are available under [CC BY 4.0](paper/LICENSE.md). See [NOTICE](NOTICE) for attribution. The [source archive](archive/) preserves an earlier draft for provenance. Its discussion and verification summary are superseded by the [current manuscript](paper/Williamson.pdf).
