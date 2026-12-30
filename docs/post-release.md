# Lean results after v1.0.0

The [archived preprint and software](https://doi.org/10.5281/zenodo.25770052) correspond to [commit e74db94](https://github.com/nicholasoxford/williamson-rk-polynomial-relations/tree/e74db94f5ba3e94806735173f9244d257955b80e). The paper, coefficient data and earlier proof sources are unchanged. The first 22 additional Lean modules strengthen the proof of the main results. Nine more cover the [two short methods](short-methods.md). The [tree criterion at arbitrary order and the recursive construction](composition.md) are proved in thirteen further modules. [PaddingRank](../proof/PaddingRank.lean) bounds the rank at the padded solution by 972. Cite the commit used when relying on these additions.

## From the tree equations to a norm estimate

Let a method start with the supplied state and zero velocity. For every certified cutoff from 1 through 11, [one_step_iff](../proof/ClassicalOrder.lean) proves equivalence between the retained order conditions and the following statement. For every dimension, every real autonomous vector field of class at least C^(p+1) on the whole coordinate space and every solution defined near zero, the error after one step from the exact initial state satisfies

$$
\|\operatorname{advance}(h)-y(h)\|_\infty = O(|h|^{p+1}) \quad (h\to0).
$$

The limit is two-sided. The constant can depend on the field, solution and coefficients. The theorem also covers smooth fields. The solution is assumed to satisfy its differential equation in a neighborhood of zero. Existence of the solution and accumulation of errors over many steps are separate questions.

1. [Necessity](../proof/OrderNecessity.lean) holds for any tree at any order. A polynomial system with as many coordinates as the chosen tree has vertices isolates its error coefficient. A right-sided little-o estimate already forces that coefficient to vanish. [TableOrder](../proof/TableOrder.lean) also gives a single finite test problem for each cut.
2. [SmoothTaylor](../proof/SmoothTaylor.lean) bounds the multivariate Taylor remainder by restricting the field to lines. [Children](../proof/Children.lean) identifies the parent of every admissible tuple of children. [Directions](../proof/Directions.lean) constructs the coefficient vectors in triangular order. [SeriesTaylor](../proof/SeriesTaylor.lean) groups ordered tuples by their parent, counting repeated children with their actual multiplicities. Terms beyond the cut are absorbed into the norm bound.
3. [SeriesStep](../proof/SeriesStep.lean) propagates the expansion through both registers. [SeriesFlow](../proof/SeriesFlow.lean) uses the same expansion for the local solution. [FlowError](../proof/FlowError.lean) passes from a bound on the differential equation residual to a bound on the error by a mean-value argument.
4. [exact_classical_order](../proof/ClassicalOrder.lean) combines this equivalence with uniqueness in each active cube, invertibility and the two axis intervals. A single [85-dimensional polynomial test](../proof/OrderBoxes.lean) gives a strictly positive coefficient of the next error in one coordinate throughout each cube. The conclusions about order apply to the exact roots with fixed inactive entries.

## The ideal and the stage threshold

[RelationIdeal](../proof/RelationIdeal.lean) identifies the kernel of simultaneous evaluation on all nonempty stage lists with real coefficients and first A entry zero. Its generators are the solved equations for the discarded variables. [ExactSpecialization](../proof/ExactSpecialization.lean) proves that every universal relation vanishes at the exact target without assuming that a method attains it.

[RawIdeal](../proof/RawIdeal.lean) proves a second description of this same ideal in the canonical table variables. The generators are the checked triples and lifts from the input rows supported within the cut. [RationalElimination](../proof/RationalElimination.lean) rechecks the elimination plan after zeroing later rows and proves recovery over commutative rational algebras. Applying recovery in the polynomial quotient proves equality of ideals, which is stronger than comparing their real zero sets. This concerns polynomials encoded by the checked rows. Independent scripts connect the input text and JSON data to their generators.

[StageRank](../proof/StageRank.lean) parametrizes all lists of length s with the first A entry fixed to zero. With r retained rows, full derivative rank is attained exactly for s at least ⌈(r+1)/2⌉. At and above this threshold the full-rank locus is open and dense and contains a dense principal Zariski open set. In particular the threshold is 905 for 1,808 rows. The argument pads certified witnesses with zero stages. It gives no guarantee that a particular target is a regular value or that a shorter singular solution is impossible.

## Splitting and proof boundaries

[Shear](../proof/Shear.lean) proves the two-register conversion for nonzero shear lengths and the averaged last step. [ShearSeparation](../proof/ShearSeparation.lean) proves that B₁ + A₂ B₂ is strictly below −0.004 throughout every active cube. [DirectShear](../proof/DirectShear.lean) excludes both direct coefficient lists in the stated order. This leaves other equivalences open. The [two short-method proofs](short-methods.md) establish exact order six at 13 and 14 stages. The [symmetric composition proof](composition.md) gives exact order twelve at 486 stages. The numerical experiments remain separate from Lean.

## Reproduction

Run the [full verifier](verification.md) from a clean checkout. The two shell scripts [check-boxes.sh](../proof/check-boxes.sh) and [check-rank.sh](../proof/check-rank.sh) include the additional modules with warnings treated as errors. The local logs cover [the first 22 modules](../evidence/post-release.log), [the nine short-method modules](../evidence/short-lean.log) and [the thirteen modules for general order and composition](../evidence/composition.log). The [Linux workflow](https://github.com/nicholasoxford/williamson-rk-polynomial-relations/actions) runs the complete suite on each revision. The archived [v1.0.0 run](https://github.com/nicholasoxford/williamson-rk-polynomial-relations/actions/runs/52622744019) covers the original release.

The general Taylor, flow and arbitrary-order necessity proofs use the standard Lean axioms. The finite table and rank results additionally rely on compiler-trusted evaluation. The audit and extensions received extensive assistance from OpenAI Codex. Human review remains partial.
