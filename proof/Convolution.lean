import ScalarBox

/-! A finite convolution on the power coefficients, proved to be bounded
termwise by an integer computation. That computation agrees with the ten
upper power polynomials in AxisCertificates. -/

namespace Williamson.Scalar
open Boxes Finset Bernstein

def index (imag : Bool) (k : ℕ) := if imag then 2 * k else k

def parity (imag : Bool) (k j : ℕ) := if imag then k + j else k

def term {R : Type} [OfNat R 0] [Neg R] [Mul R]
    (imag : Bool) (k : ℕ) (v : ℕ → R) (i j : ℕ) : R :=
  if i+j = index imag k then
    if parity imag k j % 2 = 0 then v i * v j else -(v i * v j)
  else 0

noncomputable def conv (s : ℕ) (imag : Bool) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (s + 1), ∑ j ∈ range (s + 1), term imag k v i j

def upper (s : ℕ) (imag : Bool) (v : ℕ → I) (k : ℕ) : ℚ :=
  ((∑ i ∈ range (s + 1), ∑ j ∈ range (s + 1), (term imag k v i j).hi : ℤ) : ℚ) /
    (scale : ℚ)

theorem upper_bound {s : ℕ} {v : ℕ → ℝ} {z : ℕ → I}
    (hv : ∀ i ≤ s, Holds (z i) (v i)) (imag : Bool) (k : ℕ) :
    conv s imag v k ≤ (upper s imag z k : ℝ) := by
  unfold conv upper
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, le_div_iff₀ positive]
  simp only [Int.cast_sum, sum_mul]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  have hp := holds_mul (hv i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (hv j (Nat.le_of_lt_succ (mem_range.mp hj)))
  have hh : Holds (term imag k z i j) (term imag k v i j) := by
    unfold term
    split
    · split
      · exact hp
      · exact holds_neg hp
    · exact holds_zero
  exact hh.2

def checkConv (m : Method) (imag : Bool) : Bool :=
  let z := polynomial m
  let p := build m imag
  (List.range (p.degree+1)).all fun k =>
    decide (upper (stages m) imag (fun i => z[i]?.getD 0) (k + p.exponent) = p.coeff k)

theorem checked : tables.all (fun m => checkConv m false && checkConv m true) = true := by
  native_decide

theorem coeff_bound (m : Method) (hm : m ∈ tables) {x : ℕ → ℝ} (hx : Admissible m x)
    (imag : Bool) (k : ℕ) (hk : k ≤ (build m imag).degree) :
    conv (stages m) imag (power (stages m) x) (k + (build m imag).exponent) ≤
      ((build m imag).coeff k : ℝ) := by
  have h := List.all_eq_true.mp checked m hm
  have ha : checkConv m imag = true := by
    cases imag
    · exact (Bool.and_eq_true _ _ |>.mp h).1
    · exact (Bool.and_eq_true _ _ |>.mp h).2
  have hb := List.all_eq_true.mp ha k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [← of_decide_eq_true hb]
  exact upper_bound (polynomial_enclosure m hm hx) imag _

/-- Instantiating the stability criterion now requires the algebraic
factorization alone. The coefficient-wise interval inequalities are discharged. -/
theorem axis_of_factorization (m : Method) (hm : m ∈ tables) {x : ℕ → ℝ}
    (hx : Admissible m x) (imag : Bool) {u a : ℝ} (h0 : 0 ≤ u)
    (h1 : u ≤ (build m imag).endpoint)
    (he : a ^ 2 - 1 = u ^ (build m imag).exponent *
      ∑ j ∈ range ((build m imag).degree + 1),
        conv (stages m) imag (power (stages m) x) (j + (build m imag).exponent) * u ^ j) :
    |a| ≤ 1 ∧ (0 < u → |a| < 1) :=
  supplied_axis_of_coefficients m hm imag h0 h1 _ (coeff_bound m hm hx imag) he

#print axioms upper_bound
#print axioms coeff_bound
#print axioms axis_of_factorization
end Williamson.Scalar
