# Numerical audit

The initial archive and all published checks are independent of the multistart optimization. The following two scripts can be run from the release root with the certificate directory as their only argument.

```sh
python3 scripts/check_boxes.py certificates
python3 scripts/check_experiments.py certificates
```

## Box checks

The first script uses Python's standard library. It reads only the five coefficient JSON files. It enumerates rooted trees by increasing parent labels, builds an explicit Butcher tableau by working backward in each row, and propagates interval derivatives through the resulting stage sums. Endpoints use integer multiples of 10^(-130), with outward division. At each node the program intersects its interval with the interval implied by its center value and the sum of the absolute derivative bounds times the box radius. Convexity of the coefficient box justifies the intersection by integration along a segment.

Decimal Gaussian elimination proposes an approximate inverse C. Every bound used in the proof is independently checked after quantization. Write J₀ for the exact active Jacobian at the center, J for the Jacobian on the box, and δ for the computed upper bound on ‖I − CJ₀‖∞. The check δ < 1 proves C and J₀ invertible. Since J₀⁻¹ = (CJ₀)⁻¹ C, the two bounds for the paper's exact preconditioner are ‖CG₀‖∞ / (1 − δ) and (δ + ‖I − CJ‖∞) / (1 − δ). Strict comparisons check every stated η and ρ upper bound and the contraction inequality. The script also bounds the maximum residual over all 17 or 37 tree equations at each center, independently of the two omitted equations.

The stability coefficients are computed by repeated powers of the explicit Butcher matrix. The next chain defect is positive throughout a box that allows even inactive entries to vary. For both axes, replace every remaining power coefficient by its upper bound, after stripping out the origin factor valid at the exact method. This gives an upper polynomial on the nonnegative half-line. On a candidate subinterval [l,r] the substitution u = (l + rt)/(1+t), followed by multiplication by (1+t)^d, gives a polynomial whose coefficients are the Bernstein coefficients times positive binomial coefficients. Strict negativity of every coefficient proves negativity on [l,r], with the right endpoint covered by the leading coefficient. Exact rational bisection terminates in the reported piece counts.

## Convergence checks

The second script uses mpmath at 75 decimal digits. It integrates the oscillator in two real coordinates and the Riccati equation using full tableaus. For the rotations, consecutive tableau-row differences give the independent exponential increments. The script composes unit quaternions and measures the Frobenius error by √8 times the norm of the vector part of the relative quaternion. The W18 errors and all 28 oscillator errors and seven printed slopes round as reported.

The 26 YRK135 decimal entries in the auxiliary Python file match the transcription in [Bazavov, Appendix A, pp. 33–34](https://arxiv.org/pdf/2007.04225). The W18 appendix entries agree with rounding each full center to 17 significant digits. These experiments concern the stored decimal centers. Interval existence and the exact stability statements concern the real roots.

## Lean stability argument

The two initial modules are `Bernstein` and `AxisCertificates`. The remaining modules can be built in order as `ScalarBox`, `Convolution`, `LowPowers`, `ScalarStep`, `ScalarSigns`, `BoxStability`. They need the initial modules, `Endpoints`, and the box proof through `BoxRun`.

* `Bernstein` proves the power-to-Bernstein conversion, one-step de Casteljau recurrence, the left and right affine subdivision laws, and the sign criterion on a finite binary subdivision.
* `AxisCertificates` constructs exact rational upper polynomials from the supplied interval arrays. The finite check certifies negativity for all ten intervals. The general rational-to-real soundness proof uses only the standard Lean axioms.
* `ScalarBox` specifies admissible coefficient tuples by decimal centers, fixing inactive entries and permitting the stated active radius. A pure coefficient recurrence tracks the scalar solution and velocity polynomials. Induction proves interval containment. A finite equality check transfers this to the original array output.
* `Convolution` proves upper bounds on signed pair products of those coefficients. Another finite equality check compares the resulting coefficient bounds with the upper polynomials in `AxisCertificates`.
* `ScalarStep` proves that applying the actual complex scalar two-register step to one gives the polynomial represented by these coefficients. `ScalarSigns` expands its squared modulus on both axes.
* `LowPowers` derives exact cancellation of the low imaginary terms from the chain targets by the binomial theorem.
* `BoxStability` ties the table's specific chain indices to the scalar coefficients, checks the positive next-order chain defect and applies the sign argument after exact factorization. The negative real interval is valid throughout the coefficient box. The imaginary interval requires exact low-order chain values, obtained from the reduced tree equations at the constructed root. The statement `Boxes.Validated.boxed_stability` uses the same coefficient decoding and stage list as the root proof and takes membership in `Boxes.tables`, `InBox v radius`, and `G m v = 0` as its inputs.

The finite checks use `native_decide` and therefore trust Lean's compiler for Boolean evaluation. These results concern scalar absolute stability and the supplied tree conditions. They provide no claim about maximal stability intervals, internal amplification, or an end-to-end formal deduction of general nonlinear convergence from the order criterion.

The [later analytic proof](post-release.md) establishes a one-step error bound for the exact roots on sufficiently smooth autonomous systems. A convergence theorem over a fixed time interval would also need control of accumulated errors.
