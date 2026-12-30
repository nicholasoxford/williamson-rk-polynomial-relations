# Lean supplement to Polynomial relations among Williamson Runge–Kutta weights through order eleven

Nicholas Oxford · 29 December 2026 · Supplement to v1.0.0 with [subsequent proofs](../docs/post-release.md)

## Reproduction

Lean 4.24.0 and Mathlib v4.24.0 are pinned in this folder. With elan, git, Bash and a native compiler toolchain installed, run from the directory containing this README.

```sh
lake exe cache get
lake env bash check.sh
```

The last command compiles the proofs in an empty temporary directory, reports axioms and theorem statements, then compiles and runs Minors.lean with the Lean native backend. Allow time for the native 1,808-row proof. For the theorem checks alone run `lake env bash check.sh --proofs-only`. See [recorded evidence](../evidence/) and [minors.txt](minors.txt). The single command `lean Williamson.lean` checks the basic identity and sixth-order model using only the standard library. Run the scripts with the adjacent data directory intact. The locked Mathlib revision is f897ebcf72cd16f89ab4577d0c826cd14afaafc7. A standard Lake build covers the core only. Use check.sh for the full verification including the rank and ideal proofs and the independent Minors program.

## What is proved

| Source | Result |
| --- | --- |
| Williamson.lean | Register invariants over a commutative ring, tree identity for all stage lists, linear lift and explicit 35-of-37 sufficiency model |
| Forest.lean | Soundness of triple construction and lifts using sorted child lists |
| Elimination.lean | Integer row operations and triangular recovery |
| Replay.lean | Certificate decoding, validity of raw rows, rational targets and transfer to real coordinates |
| Reductions.lean | Structural table tests, all eleven truncations and the theorem order_eleven for any finite list of real stages |
| Polynomials.lean | Existence of a rational expression in retained coordinates for each coordinate of each truncation |
| Counting.lean | Agreement of a separate truncated forest product computation with all eleven cumulative counts |
| Tangent.lean | The product and stage derivative recurrences for arbitrary differentiable coefficient paths |
| Analysis.lean | Exact-flow identity under the coordinate ODE, polynomial independence given an invertible strict derivative, and the contraction argument given bounds |
| Boxes.lean and BoxCases.lean | Executable fixed-point integer interval calculations and a theorem that the five recorded inputs pass the tests |
| Endpoints.lean | Outward-rounded scalar interval operations, magnitude bound and sum/product rules for enclosing derivatives |
| Paper.lean | Imports and displays the original declarations |
| Enumeration.lean | Closure under adjoining children through order eleven, canonical codes, representatives, correct weights, tree factorials and target equivalence for the inductive tree type |
| RankKernel, RankDet, RankJet, RankValues, RankProof and RankAlgebra | Modular determinants, integral lift to real strict derivatives, independence on fixed-length stage lists and explicit polynomial algebra isomorphism. See [proof details](../docs/rank-verification.md) |
| Bernstein and AxisCertificates | Bernstein conversion and subdivision, rational sign checks and strict real negativity of all ten upper polynomials |
| TreeAlgebra | The same rational algebra isomorphism for all inductive rooted trees through each cutoff |
| BoxEvaluator, BoxVerified, BoxJet, BoxRun, BoxBounds | Checked table data and real value, derivative and next-chain estimates |
| MatrixRoot, RegularRoots | Matrix bounds imply the contraction hypotheses, unique regular real roots and a chart for the full solution set |
| ScalarBox, Convolution, LowPowers, ScalarStep, ScalarSigns, BoxStability | Scalar recurrence, coefficient enclosures, origin cancellations, signs and actual axis intervals |
| TreeRoots | Exact rooted-tree order and both stability bounds at the certified roots |
| StageRank | Sharp threshold and open dense full-rank locus on the entire coefficient space |
| RelationIdeal, ExactSpecialization, RationalElimination, RawIdeal | Kernel generators from solved equations and from the checked raw rows, with specialization at exact targets |
| TableFlow, TableStep, TableOrder, OrderNecessity, OrderBoxes | Polynomial test systems, arbitrary-order necessity, and an explicit next-order failure |
| FlowError, SmoothTaylor, TreeExpansion, Children, Directions, SeriesTaylor, SeriesStep, SeriesFlow, ClassicalOrder | Analytic remainder estimates and the classical one-step order criterion for every cut through eleven |
| Shear, ShearSeparation, DirectShear | Exact conversion and separation of the five boxes in the given order |
| ShortBase, ShortData, ShortPoly, ShortFixed, ShortFlow, ShortRelations, ShortChecks, ShortOrder, ShortFamilies | [13- and 14-stage existence proofs](../docs/short-methods.md) with real boxes and exact classical order six |
| BoundedTree, PlanarSeries, PlanarTaylor, PlanarStep, GeneralOrder | Full tree criterion for the classical one-step estimate at arbitrary finite order |
| Composition, TripleJump, Shift, Grading, Merge, RaiseOrder, NextChain, Yoshida | [Recursive order raising](../docs/composition.md), exact order twelve at 486 stages and attainment at 905 stages |
| PaddingRank | Upper bound 972 for the rank of the retained map at the padded 905-stage solution |
| Minors.lean | Separate compiled arithmetic check of all eleven modular minors |

The main finite equivalence is Williamson.Certificate.order_reduction. At the largest truncation, order_eleven states that 1,808 distinct retained coordinates attain their exact targets if and only if all 3,047 coordinates do. This statement concerns the supplied tree table. The proof of polynomial_recovery constructs expressions whose variable type is restricted to retained entries. The syntax does not require expanding a large polynomial into monomials.

## Inputs and trust boundary

- children.txt stores each tree as its index followed by its child indices. keep.txt lists retained indices. All indices are zero based.
- raw.txt supplies the triples, attachment indices and subsequent lifts. steps.txt supplies integer combinations with their pivots. The general proofs check that the inferred equations hold and that the solve uses only known entries.
- boxes.txt contains five blocks. Each begins with order and interval endpoints in hundredths, then the active indices and the center entries, followed by rows of a preconditioning matrix. Entries of centers and matrices are integers in units of 10^(-120). The test uses radius 10^(-42). The preconditioner is a hint whose accuracy is tested on the whole active box.
- short13.txt and short14.txt encode the two [shear certificates](../docs/short-methods.md).
- The full research archive includes the generators and an exact regeneration check. No solver or Python library is needed to check these supplied inputs with Lean.

The general proofs report only standard Lean axioms. Finite calculations using native_decide additionally trust the Lean compiler via Lean.ofReduceBool and Lean.trustCompiler. No custom axiom, sorry or admitted proof is used. The native determinant executable separately checks equality against a fixed list of residues and exits with an error on a mismatch.

The proof of independence connects the natural-number rank implementation to the real derivative. The older machine-word executable serves as a cross-check. The new proof of tree completeness uses the inductive type and the finite closure test, independently of the count formula. The proof of exact_tree_order takes membership in the supplied tables as its only hypothesis. It connects the real coefficients, the inductive rooted-tree order equations and the scalar two-register recurrence. The theorem verified_chart treats the full coefficient space. See [real roots](../docs/box-verification.md) and [stability](../docs/numerical-audit.md). The Lean estimates are deliberately coarser than the numerical bounds in Table 4.

The [post-release supplement](../docs/post-release.md) gives the precise finite-dimensional hypotheses of the order proof. The stated order is local. Global accumulation of errors and experimental comparisons lie outside these theorems.
