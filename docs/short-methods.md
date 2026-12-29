# Verifying the two shorter methods

[Section 7 of the paper](../paper/Williamson.pdf) uses the averaged 2N-S6 coefficients from [Blanes and Escorihuela-Tomàs, v1, p. 4](https://arxiv.org/pdf/2604.03457v1#page=4) and the [Yoshida sevenfold composition](https://doi.org/10.1016/0375-9601(90)90092-3). The displayed D13 4(6) in [v2, p. 5](https://arxiv.org/pdf/2604.03457v2#page=5) is different. These are verifications of earlier constructions.

## What the theorems say

[ShortOrder](../proof/ShortOrder.lean) proves that there exist two real Williamson coefficient lists with first A entry zero, one of length 13 and one of length 14. Both have classical order six and fail at seven, using the [one-step norm definition](post-release.md). The statement is `Williamson.Short.shorter_methods`. This settles the two existence assertions in the corollary. The smallest possible number of stages is still open here.

[ShortFamilies](../proof/ShortFamilies.lean) proves the result within the stated parameter boxes. The averaged family uses five parameters within 10⁻¹⁷ of the v1 center. The sevenfold family uses three within 10⁻¹⁶ of the specified center. In both cases every shear length is nonzero. Existence is for exact real parameters in these boxes.

## Two independent ways to check the implications

The paper's rational calculations use a preconditioned Jacobian bound and an exact rank comparison. The Lean proof uses a polynomial contraction and explicit identities for each of the 37 residuals. Both start with the same centers and families.

Write the parameters as the center plus the box radius times a vector u in the closed unit cube. Given the small residual system F in the paper, the generator uses the center inverse C and radius ε to compute

$$
T(u)=u-\varepsilon^{-1} C F(x_0+\varepsilon u).
$$

[ShortFixed](../proof/ShortFixed.lean) tests each coordinate polynomial of T. The sum of the absolute coefficients, each weighted by one plus its total degree, is below one half. On the unit cube this bounds the value and the Lipschitz constant. The map takes the cube into itself and has a unique fixed point there. Uniqueness here concerns this particular contraction.

The generator solves rational linear systems to find polynomial multipliers. Lean checks the following identity by exact arithmetic for every tree through six.

$$
R_j(u) = \sum_i Q_{ji}(u)\bigl(u_i-T_i(u)\bigr).
$$

[ShortFlow](../proof/ShortFlow.lean) and [ShortRelations](../proof/ShortRelations.lean) construct the left side from the actual alternating updates and the tree factorials. They prove that the value at a fixed point is zero. The seventh-order chain and all shear lengths have constant terms dominating their respective nonconstant terms in absolute value. This excludes zero throughout the cube. [ShortChecks](../proof/ShortChecks.lean) applies these tests to both families using native evaluation. The proof needs no assumption about the generator, its matrix inverse or its choice of multipliers.

## Reproduction

Run `bash verify-all.sh` from the repository root. To regenerate just the numerical inputs into an existing scratch directory, use `python3 scripts/make_short.py DIRECTORY`. The generator runs [the 13-stage check](../scripts/averaged13.py) and [the 14-stage check](../scripts/shorter.py). The regular verifier also compares their generated text with the tracked files.

[ShortData](../proof/ShortData.lean) parses one polynomial per line. The lines hold the shear lengths, the coordinate polynomials of T and the multiplier polynomials in row-major order. A term is a signed numerator, a positive denominator and zero or more variable indices with repetition. Semicolons separate terms. [ShortPoly](../proof/ShortPoly.lean) proves the real evaluation rules for the sparse arithmetic. See the [compiled theorem and axiom report](../evidence/short-lean.log).

The recursive order-raising argument for the 486-stage example and its numerical check are separate from these two formal existence proofs.
