## Interval arithmetic and real order conditions

The finite proof uses the same five `Boxes.tables` records and the same
outward-rounded scalar operations as the earlier integer interval replay.
This implementation uses fixed-length vectors for both tree values and
gradients. Each active real coordinate is a perturbation around a stored
decimal center. Inactive entries remain fixed. The code uses the supplied
scaled integer matrix divided by 10¹²⁰, without assuming that it is an
exact inverse.

- `BoxEvaluator` computes the reduced residuals by evaluating the original
  tree table through index 84. The retained rows come directly from
  `Williamson.Certificate.keep`. This also covers the next chain at index
  36 for order five or 84 for order six.
- `BoxVerified` uses `native_decide` to check closure of the table prefix,
  positivity of the factorial denominators and the five finite enclosures.
  The compiler is part of the trust boundary for these checks.
- `BoxJet` proves containment for values and Fréchet derivatives under
  the elementary operations and coefficient selection. `BoxRun` lifts
  this to the actual Williamson recurrence. The theorem `satisfies_iff`
  uses the existing triangular recovery proof. The theorem `chain_fails`
  excludes the next chain throughout the closed box.
- `BoxBounds` proves the real, componentwise preconditioned bounds. The
  common radius is 10⁻⁴², the displacement bound is 10⁻⁸⁴ and the maximum
  absolute row sum of the derivative error is at most 10⁻²⁷. These
  uniform bounds are coarser than the values from ball arithmetic.
- `MatrixRoot` turns the componentwise bounds into a contraction. The
  bound on the derivative error proves that the preconditioner and
  every active Jacobian in the box are invertible.
- `RegularRoots` proves the interpretation of the active and inactive indices,
  the stage ordering and injectivity of the slice parameterization.
  It also proves strict differentiability in all coefficients. A
  surjective derivative on the active slice gives a local chart whose
  first coordinates are the reduced residuals. By `ambient_iff`, setting
  them to zero gives precisely the full order conditions. The remaining
  coordinates form a real vector space of dimension 2s − 1 − r.
  Its theorem
  `verified_root` gives a unique real root on the fixed slice, and
  `verified_chart` gives the local dimension statement in the full
  coefficient space.

Run `lake env bash check-boxes.sh` from the proof directory after
building the core modules. The integrated verifier can pass the
directory containing its compiled core modules as the script's first
argument.
