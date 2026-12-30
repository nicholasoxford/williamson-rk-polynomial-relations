# Order at any degree and a 486-stage witness

Section 7 of the [preprint](../paper/Williamson.pdf) applies [Yoshida’s triple jump](https://doi.org/10.1016/0375-9601(90)90092-3) to the [duplicated system of Blanes and Escorihuela-Tomàs](https://arxiv.org/abs/2604.03457). The following Lean proofs were added after [v1.0.0](https://doi.org/10.5281/zenodo.25770052). They verify this use of earlier constructions. See the [run transcript](../evidence/composition.log) for the trust assumptions of each theorem.

## Two distinct order criteria

[Planar.one_step_all](../proof/GeneralOrder.lean) applies at every natural order $p$ and to every finite list of real coefficient pairs. For every dimension, take an autonomous field on the whole real coordinate space of class at least $C^{p+1}$ and a solution of the differential equation near zero. The following conditions on a method are equivalent.

1. For all such fields and solutions the error of one step from the exact initial value is $O(|h|^{p+1})$ in the maximum norm as $h$ tends to zero from either side.
2. Each rooted tree with at most $p$ vertices has weight equal to the reciprocal of its tree factorial.

The first condition is the [OneStep definition](../proof/ClassicalOrder.lean). The proof treats the solution as given. It does not include accumulated errors over a fixed time interval.

[BoundedTree](../proof/BoundedTree.lean) proves finiteness of the ordered trees up to any given size. [PlanarSeries](../proof/PlanarSeries.lean) assembles a direction for each such tree from smaller ones. In [PlanarTaylor](../proof/PlanarTaylor.lean) each ordered tuple of children contributes once to its parent. Multilinearity accounts for all multiplicities. [PlanarStep](../proof/PlanarStep.lean) propagates the expansion through the stage list and bounds the differential residual for the exact series. For necessity, [OrderNecessity](../proof/OrderNecessity.lean) isolates any chosen tree with a polynomial vector field.

This proof works with every tree. Replacing them with a smaller set of independent equations requires the [polynomial presentation](post-release.md), currently certified through order eleven.

## Why the triple jump raises the order

[Composition](../proof/Composition.lean) evolves two copies of the tree weights. A Strang step updates the first copy for a half step, the second for a full step, then the first for a half step. The coordinates of the exact solution at time $s$ are $s^{|t|}/t!$, where $t!$ is the tree factorial. Suppose both copies are exact through degree $p$.

* In [Shift](../proof/Shift.lean), differentiation in the starting time removes one leaf, summed over all choices with multiplicity. Each shear preserves this rule. For a tree with $p+1$ vertices only smaller trees occur in the derivative. The derivative of the error vanishes.
* [Grading](../proof/Grading.lean) proves homogeneity under step scaling, propagation of the first possible error and exact reversal. Consequently the leading error on each component is $h^{p+1}$ times a constant independent of the starting time. Successive blocks add these errors.
* In [RaiseOrder](../proof/RaiseOrder.lean) a palindromic scheme followed by its reverse has zero net error. When the first possible error has even degree, reversal gives the same error twice. It must vanish.
* For odd $p+1$, [TripleJump](../proof/TripleJump.lean) chooses the positive root $r^{p+1}=2$ in $(1,2)$ and takes $a=1/(2-r)$, $b=-ra$. The three blocks at scales $a,b,a$ advance by one time step and cancel the first error because $2a^{p+1}+b^{p+1}=0$. The composition remains a palindrome, so the following even degree vanishes too.

[Merge](../proof/Merge.lean) proves that adjacent half shears combine with nonzero length at every level. The last half shear leaves the second component unchanged. Deleting that half shear and applying the [two-register conversion](../proof/Shear.lean) gives the explicit coefficients in `Composition.method`.

## What the witnesses establish

| Declaration in [Yoshida.lean](../proof/Yoshida.lean) | Conclusion |
|---|---|
| `classical_all` | Level $k$ uses $2\cdot 3^k$ stages and has classical one-step order at least $2(k+1)$ for smooth fields. |
| `order_twelve` | Level five has 486 stages and order at least twelve. |
| `exact_twelve` | The same method fails at order thirteen. |
| `target_905` | Appending 419 zero stages preserves every weight and gives the order-eleven target at 905 stages. |
| `retained_905` | This padded method satisfies all 1,808 retained equations in the supplied table. |

The full tree criterion, the general order-raising proof, the order-twelve lower bound and the tree-level 905-stage witness use only the standard Lean axioms. [NextChain](../proof/NextChain.lean) additionally uses compiler-trusted integer arithmetic. It brackets all five positive outer scales by consecutive multiples of $10^{-120}$, replays the thirteen chain coordinates in both copies and bounds the next residual strictly between 0.09195 and 0.09196. The table-level result also uses compiler-trusted evaluation of the finite certificates.

The separate [Arb script](../scripts/yoshida486.py) checks the residuals for 7,813 trees through order twelve. The proof of equality comes from the preceding order argument. The 905-stage witness establishes that the target is in the image. Whether the target has a full-rank preimage at that stage count remains open.

## Why this 905-stage solution is singular

The zero padding gives a concrete obstruction. At a stage with both coefficients zero the base state stays fixed. Its next increment equals the force at that state. Differentiate the position update in any direction of coefficient space. At the zero pair only the variation in the current $B_i$ contributes a new term. For a tail of zero pairs the force is the same in all these terms, so the entire tail enters through one scalar, the sum of its $B_i$ variations.

[PaddingRank.lean](../proof/PaddingRank.lean) formalizes this argument for the derivative with respect to **all** coefficients of the long method. A prefix of $k$ stages with $k>0$ has $2k-1$ free entries. Here $k$ denotes the prefix length, independent of the recursion level above. With any number of appended zero pairs, the derivative factors through at most $2k$ dimensions. In particular, for the 486-stage prefix we have

$$
\operatorname{rank} D\Phi_{\rm retained} \leq 2\cdot486=972<1808.
$$

The bound applies to the specific padded point. It does not rule out a different solution with rank 1,808. The [generic rank theorem](post-release.md) establishes full rank on an open dense set of the ambient coefficient space. The exact order conditions restrict the coefficients to a much smaller set.

The [axiom report](../evidence/padding-rank.log) separates the rank bound, which uses standard Lean axioms, from the combined statement about the supplied table, which uses compiler-trusted evaluation.
