# Literature and scope of the Williamson results

Review date 29 December 2026. Prepared with OpenAI assistance for independent review.

## What the comparison supports

The finite calculation concerns **polynomial relations among classical weights** as all real Williamson coefficients and all finite stage counts vary, before imposing consistency. The key comparison is with a presentation of this algebra and a matching independence proof. Neither the number of ordered words recovered from classical weights nor the number of order conditions for a particular tableau answers this question.

| Truncation order | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Classical weights through this order | 17 | 37 | 85 | 200 | 486 | 1,205 | 3,047 |
| Retained coordinates in the manuscript | 17 | 35 | 76 | 164 | 362 | 803 | 1,808 |
| First stage count allowed by row rank | 9 | 18 | 39 | 83 | 182 | 402 | 905 |

The search found no earlier matching presentation through order eleven, witnesses attaining these ranks at the indicated stage counts, or matching regular coefficient boxes W09, W10, W18, W19 and W20. These are bounded search findings. They do not establish priority or completeness beyond the stated truncation.

## The alternating identity has antecedents

Cristopher Salvi, Joscha Diehl, Terry Lyons, Rosa Preiss and Jeremy Reizenstein, [*A structure theorem for streamed information*](https://doi.org/10.1016/j.jalgebra.2023.07.024), Journal of Algebra 634 (2023), 911–938, Lemma 3.13, p. 920, give the area-Jacobi identity. See also the [preprint](https://arxiv.org/abs/2212.00134). For the chronological convention $[x,y]=\int x\,dy-y\,dx$, reversing the sign of the left-half-shuffle bracket, it reads

$$
\sum_{\rm cyc} [[x,y],z]=\sum_{\rm cyc}z[x,y].
$$

The unsigned chapter [*Forward order for general Williamson coefficients*](https://github.com/luke-a-thompson/LeanBSeries/blob/7a5bdcdf1c704079df8ec91e381e2fd65dc7df4c/williamson_order_transfer.pdf) in Luke Thompson’s LeanBSeries repository (commit dated 28 November 2026) supplies the specialization. Lemma 1.3 and equation (3) express the area of two tree paths as the difference of two root grafts. In the manuscript’s notation the first pair gives $\mathcal I(z_a F_b-z_b F_a)=-Q_3$. Applying the same formula to the outside bracket and summing cancels the cross terms. The two sides become $-D$ and $-q\cdot Q$. Thus the alternating identity follows from these earlier ingredients.

Another route uses the shuffle product and A. Poznanski, [*Order transfer for Williamson methods on Lie groups*](https://github.com/PalomarArchive/atp89--williamson-bazavov-order-transfer--2b55a584157f/blob/5230b8e70037d2cf44876af0e4ca275d5802328f/paper.pdf) (14 December 2026), Lemma 3, equation (7), pp. 5–6. A. Bazavov’s [all-order preprint](https://arxiv.org/abs/2612.41414v1) (24 December 2026) gives exchange and shuffle rules in (42)–(43), polynomial recovery of ordered weights in Theorem 1 and order transfer in Theorem 2. These results leave the independence of the classical generators to be checked separately.

For the transfer question see also [Bazavov’s original conjecture](https://doi.org/10.1007/s10543-021-00892-x), [T. Alexander Lystad’s order-three proof, v1.0.1](https://doi.org/10.5281/zenodo.21770872) and the [anonymous order-six preprint](https://doi.org/10.5281/zenodo.23501588). Bazavov’s [tableau constraints](https://doi.org/10.1007/s10543-026-01139-3) and [factorization, §5.4](https://arxiv.org/abs/2506.08444) concern the recurrence and specific examples.

## Why stage counts need qualification

S. Blanes and A. Escorihuela-Tomàs, [*D-splitting methods*](https://arxiv.org/pdf/2604.03457v2#page=3) (7 July 2026), §§3.1–3.2, (6)–(8), duplicate the state with $u'=f(v)$ and $v'=f(u)$. Starting both components at the input, alternating shears of nonzero lengths $d_i$ give the latest state $y_i=y_{i-2}+h d_i f(y_{i-1})$. Direct substitution gives Williamson coefficients $A_1=0$, $B_i=d_i$ and $A_i=-d_{i-1}/d_i$ for $i\ge2$. Averaging the final two states only halves the last $B_i$.

H. Yoshida, [*Construction of higher order symplectic integrators*](https://doi.org/10.1016/0375-9601(90)90092-3), Physics Letters A 150 (1990), 262–268, Table 1, solution A, gives a sevenfold symmetric composition. See also S. Blanes, F. Casas and M. Thalhammer, [*Splitting and composition methods with embedded error estimators*](https://doi.org/10.1016/j.apnum.2019.07.022) (2019), [equation (14)](https://personales.upv.es/serblaza/2019_APNUM.pdf#page=4) and [coefficients](https://personales.upv.es/serblaza/2019_APNUM.pdf#page=6). Merging adjacent shears gives 15 evaluations. The last shear leaves one component unchanged, so that component already has sixth order after **14 evaluations**. This Williamson consequence is a deduction from the constructions. The 27 parameters preclude row rank 35. Recursive symmetric compositions likewise give arbitrarily high order with unrestricted stage counts.

### A 13-stage sixth-order example in the first preprint version

The **first version** of Blanes and Escorihuela-Tomàs, [*D-splitting methods: 2N-storage embedded explicit Runge-Kutta methods at any order using splitting methods*](https://arxiv.org/pdf/2604.03457v1#page=4) (3 April 2026), prints the 2N-S6 coefficients on p. 4, immediately before §3.3. The [revised version, p. 5](https://arxiv.org/pdf/2604.03457v2#page=5), discusses the averaged sixth-order scheme but prints a different example, D13 4(6), in (11). That example targets order six for linear problems. At its printed decimals, the order-five tree with four leaves misses its target by more than 0.0013.

The following certification of a nearby exact 2N-S6 solution uses the earlier coefficients. In the five variables $a_1,a_2,a_3,b_1,b_2$, put $a_4=1-2(a_1+a_2+a_3)$ and $b_3=1/2-b_1-b_2$. Reflect the lengths $(a_1,b_1,a_2,b_2,a_3,b_3,a_4)$ about the last entry to obtain 13 shears. Take both order-three residuals on the last updated component and three residuals on the final average, those for child lists $(0,0,0,0)$, $(0,0,1)$ and $(0,3)$ in the manuscript’s numbering. Their degrees are 3, 3, 5, 5 and 5. Multiplication by all monomials up to total product degree six gives 130 rows on 462 monomials. Their rational rank is 129, unchanged on adjoining all 37 averaged residuals. Thus the five equations suffice.

With the printed decimals as center and radius $10^{-17}$, preconditioning by the inverse center Jacobian gives displacement below $3\times10^{-18}$ and derivative norm below $4\times10^{-13}$ in the infinity norm. Exact translation of each polynomial and summation of the absolute monomial bounds certify these inequalities. The resulting contraction has a fixed point. Every shear length exceeds 0.009 in magnitude and the averaged seventh-order chain residual is below $-2\times10^{-5}$ throughout the box. This gives an exact **13-stage order-six** example. The 25 free Williamson coefficients at this stage count cannot give row rank 35. Whether a shorter scheme exists is a separate question.

### A 486-stage example at order twelve

For even $p=2,4,6,8,10$, use Yoshida’s (4.12)–(4.14) to replace a symmetric order-$p$ step by the composition with factors $x,y,x$, where $r=2^{1/(p+1)}$, $x=1/(2-r)$ and $y=-rx$. The formal logarithm on the duplicated system is odd by symmetry. Since $2x+y=1$ and $2x^{p+1}+y^{p+1}=0$, the leading error cancels and the order increases by at least two. The symmetry argument takes place before projecting to one component.

Starting with one Strang step, this gives $3^5=243$ factors. Within each scaled copy, adjacent sums of lengths stay nonzero by induction. At block boundaries they equal $(x+y)$ times the previous common endpoint length, nonzero because $1<r<2$. The merged composition has 487 alternating shears. Omitting the last leaves one component of order at least twelve after 486 evaluations. At 1,536-bit precision all 7,813 Williamson residual intervals through order twelve contain zero and have absolute bound below $3.49\times10^{-418}$. The composition argument establishes the exact lower bound on order. The thirteenth-order chain residual lies in $(0.09195,0.09196)$.

The direct shear parametrization above forces $B_1+A_2 B_2=0$ for three or more stages. At the five supplied centers this expression is approximately −0.100704, −0.039836, −0.004868, −0.061869 and −0.078327, respectively. For box radius $r=10^{-42}$ its variation is at most $(1+|A_2|+|B_2|+r)r<4r$. This distinguishes all five boxes from the direct shear parametrization in the given stage order. It does not test arbitrary method equivalences.

## Other low-storage methods and numerical references

- [J. H. Williamson (1980)](https://doi.org/10.1016/0021-9991(80)90033-9) is the historical reference. The recurrence was checked against [D. I. Ketcheson (2010)](https://doi.org/10.1016/j.jcp.2009.11.006), §2.1, Algorithm 1. Section 6 reports fifth- and sixth-order methods in other storage classes.
- [Kennedy, Carpenter and Lewis (2000)](https://doi.org/10.1016/S0168-9274(99)00141-5) give nine-stage fifth-order 2R+ methods. In the [NASA report](https://www.cs.odu.edu/~mln/ltrs-pdfs/icase-1999-22.pdf), §3.6 and Table 1, the S, C and M tableaux have $a_{31}=a_{41}=b_1$, $a_{42}=b_2$, $a_{21}\ne b_1$ and $a_{32}\ne b_2$. They violate the necessary Williamson identity $(a_{31}-a_{21})(a_{42}-a_{32})=a_{32}(a_{41}-a_{31})$.
- [Y.-A. Yan (2017)](https://doi.org/10.1063/1674-0068/30/cjcp1703025), Table II, gives a 13-stage method of nonlinear order five with enhanced linear order. All 26 coefficient strings in the comparison agree with [Bazavov’s Appendix A, pp. 33–34](https://arxiv.org/pdf/2007.04225#page=33).
- [Butcher (1963)](https://doi.org/10.1017/S1446788700027932), (27) and (31), supplies the classical order framework. Numerical background includes [Rump (2010), §13](https://doi.org/10.1017/S096249291000005X), [Farouki (2012)](https://doi.org/10.1016/j.cagd.2012.03.001), [Arb](https://doi.org/10.1109/TC.2017.2690633) and [FLINT 3.6.0](https://github.com/flintlib/flint/releases/tag/v3.6.0). The formalization uses [Lean 4](https://doi.org/10.1007/978-3-030-79876-5_37) and [Mathlib](https://doi.org/10.1145/3372885.3373824).

## Search limits

The review searched arXiv, Crossref, OpenAlex, public GitHub records, Zenodo, Hexagon and web indexes using combinations of Williamson, 2N-storage, low-storage, D-splitting, elementary weights, algebraic independence, rank, order and stage counts. It also checked the count sequences against OEIS. Full texts were inspected for the key mathematical comparisons. Access to Williamson’s original article was limited to its record and abstract. Farouki’s survey was checked bibliographically with supplementary author materials. The coefficient transcription check used Bazavov’s printed decimals. Unindexed manuscripts, private code, differently parametrized schemes and recent deposits remain possible gaps.
