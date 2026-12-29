import Bernstein
import Boxes
import Mathlib.Data.Rat.BigOperators

/-! Exact rational sign certificates for the ten upper polynomials computed
from the stored coefficient boxes. The main result applies to any real
residual below the relevant upper polynomial. Relating a real RK step to the
interval arrays in Boxes.polynomial remains a separate obligation.
-/

namespace Williamson.Bernstein
open Finset
namespace Rational

def convert (d : ℕ) (L : ℚ) (c : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ range (k + 1), c j * L ^ j * (k.choose j : ℚ) / (d.choose j : ℚ)

def lHalf (b : ℕ → ℚ) (k : ℕ) : ℚ :=
  (∑ j ∈ range (k + 1), b j * (k.choose j : ℚ)) / 2 ^ k

def rHalf (d : ℕ) (b : ℕ → ℚ) (k : ℕ) : ℚ :=
  lHalf (fun i => b (d - i)) (d - k)

def good (d : ℕ) (b : ℕ → ℚ) : Bool :=
  (List.range (d + 1)).all (fun k => decide (b k < 0))

def test (d : ℕ) : ℕ → (ℕ → ℚ) → Bool
  | 0, b => good d b
  | n + 1, b => good d b || (test d n (lHalf b) && test d n (rHalf d b))

noncomputable def real (b : ℕ → ℚ) (k : ℕ) : ℝ := b k

theorem real_convert (d : ℕ) (L : ℚ) (c : ℕ → ℚ) :
    real (convert d L c) = converted d L (real c) := by
  funext k
  simp [real, convert, converted, Rat.cast_sum]

theorem real_lHalf (b : ℕ → ℚ) :
    real (lHalf b) = left (1 / 2) (real b) := by
  funext k
  simp only [real, lHalf, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_natCast, left, eval, basis]
  rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have hp : (1 / 2 : ℝ) ^ j * (1 - 1 / 2) ^ (k - j) = 1 / 2 ^ k := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← pow_add, Nat.add_sub_of_le h,
      div_pow, one_pow]
  rw [mul_assoc (k.choose j : ℝ), hp]
  ring

theorem real_rHalf (d : ℕ) (b : ℕ → ℚ) :
    real (rHalf d b) = right d (1 / 2) (real b) := by
  rw [right, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
  change reverse d (real (lHalf (fun i => b (d - i)))) = _
  rw [real_lHalf]
  rfl

theorem good_sound {d : ℕ} {b : ℕ → ℚ} (h : good d b = true) :
    Verified d (real b) := by
  apply Verified.leaf
  intro k hk
  have he := (List.all_eq_true.mp h) k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hn : b k < 0 := of_decide_eq_true he
  unfold real
  exact_mod_cast hn

theorem test_sound {d n : ℕ} {b : ℕ → ℚ} (h : test d n b = true) :
    Verified d (real b) := by
  induction n generalizing b with
  | zero => exact good_sound h
  | succ n ih =>
    simp only [test, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with g | ⟨hl,hr⟩
    · exact good_sound g
    · apply Verified.split
      · rw [← real_lHalf]
        exact ih hl
      · rw [← real_rHalf]
        exact ih hr
end Rational

/-- Upper bounds for the residual power coefficients. Units are 10⁻¹²⁰.
The real case bounds the coefficients of (P(-u)^2-1)/u. The imaginary
case uses u = y² and drops the powers up to and including floor(p/2).
That truncation requires order p at the exact root. -/
structure Upper where
  degree : ℕ
  exponent : ℕ
  endpoint : ℚ
  coeff : ℕ → ℚ

def build (m : Boxes.Method) (imag : Bool) : Upper := Id.run do
  let z := Boxes.polynomial m
  let mut a : Array Boxes.I := Array.replicate (2 * z.size - 1) 0
  for i in [:z.size] do
    for j in [:z.size] do
      let w := z[i]! * z[j]!
      let k := i + j
      if imag then
        if k % 2 == 0 then
          a := a.set! (k/2) (a[k/2]! + if (k/2+j)%2 == 0 then w else -w)
      else
        a := a.set! k (a[k]! + if k%2 == 0 then w else -w)
  let e := if imag then m.order / 2 + 1 else 1
  let d := (if imag then z.size else a.size) - 1 - e
  let L : ℚ := if imag then ((m.im : ℚ) / 100)^2 else (m.re : ℚ) / 100
  return ⟨d, e, L, fun j => ((a[j + e]?.getD 0).hi : ℚ) / (Boxes.scale : ℚ)⟩

def Upper.passes (p : Upper) : Bool :=
  decide (0 < p.endpoint) &&
    Rational.test p.degree 3 (Rational.convert p.degree p.endpoint p.coeff)

theorem Upper.verified {p : Upper} (h : p.passes = true) :
    0 < (p.endpoint : ℝ) ∧
      Verified p.degree (converted p.degree p.endpoint (Rational.real p.coeff)) := by
  obtain ⟨hp,hb⟩ := Bool.and_eq_true _ _ |>.mp h
  have hr : 0 < p.endpoint := of_decide_eq_true hp
  refine ⟨by exact_mod_cast hr, ?_⟩
  rw [← Rational.real_convert]
  exact Rational.test_sound hb

/-- Stage counts, orders, exponents, polynomial degrees and interval endpoints.
Imaginary endpoints here are already squared. -/
structure Report where
  stages : ℕ
  order : ℕ
  realExponent : ℕ
  realDegree : ℕ
  realEndpoint : ℚ
  imagExponent : ℕ
  imagDegree : ℕ
  imagEndpoint : ℚ
  deriving DecidableEq

def report (m : Boxes.Method) : Report :=
  let r := build m false
  let i := build m true
  ⟨(m.xs.size + 1) / 2, m.order, r.exponent, r.degree, r.endpoint, i.exponent,
    i.degree, i.endpoint⟩

theorem endpoints : Boxes.tables.map report = [
    ⟨9, 5, 1, 17, 32/10, 3, 6, (17/10)^2⟩,
    ⟨10, 5, 1, 19, 41/10, 3, 7, (178/100)^2⟩,
    ⟨18, 6, 1, 35, 6, 4, 14, (45/10)^2⟩,
    ⟨19, 6, 1, 37, 75/10, 4, 15, 9^2⟩,
    ⟨20, 6, 1, 39, 81/10, 4, 16, (46/10)^2⟩] := by
  native_decide

theorem ten_checks :
    Boxes.tables.all (fun m => (build m false).passes && (build m true).passes) = true := by
  native_decide

theorem supplied (m : Boxes.Method) (hm : m ∈ Boxes.tables) (imag : Bool) :
    (build m imag).passes = true := by
  have h := List.all_eq_true.mp ten_checks m hm
  cases imag
  · exact (Bool.and_eq_true _ _ |>.mp h).1
  · exact (Bool.and_eq_true _ _ |>.mp h).2

noncomputable def Upper.value (p : Upper) (u : ℝ) :=
  ∑ j ∈ range (p.degree + 1), (p.coeff j : ℝ) * u ^ j

theorem supplied_negative (m : Boxes.Method) (hm : m ∈ Boxes.tables) (imag : Bool)
    {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ (build m imag).endpoint) :
    (build m imag).value u < 0 := by
  obtain ⟨hp,hc⟩ := Upper.verified (supplied m hm imag)
  exact power_negative hp hc h0 h1

/-- For each supplied box, an upper envelope hypothesis on the factored
residual suffices for stability. The certificate and its signs are discharged. -/
theorem supplied_axis (m : Boxes.Method) (hm : m ∈ Boxes.tables) (imag : Bool)
    {u a : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ (build m imag).endpoint)
    (h : a ^ 2 - 1 ≤ u ^ (build m imag).exponent * (build m imag).value u) :
    |a| ≤ 1 ∧ (0 < u → |a| < 1) := by
  have hs := supplied_negative m hm imag h0 h1
  constructor
  · apply abs_le_of_sq_le_sq _ zero_le_one
    have hp := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h0 (build m imag).exponent) hs.le
    linarith
  · intro hu
    have hp := mul_neg_of_pos_of_neg (pow_pos hu (build m imag).exponent) hs
    rw [abs_lt]
    constructor <;> nlinarith

/-- The remaining numerical input can instead be supplied one coefficient at
a time, after establishing the exact factorization at the method in question. -/
theorem supplied_axis_of_coefficients (m : Boxes.Method) (hm : m ∈ Boxes.tables)
    (imag : Bool) {u a : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ (build m imag).endpoint)
    (c : ℕ → ℝ) (hc : ∀ j ≤ (build m imag).degree, c j ≤ ((build m imag).coeff j : ℝ))
    (he : a ^ 2 - 1 = u ^ (build m imag).exponent *
      ∑ j ∈ range ((build m imag).degree + 1), c j * u ^ j) :
    |a| ≤ 1 ∧ (0 < u → |a| < 1) := by
  apply supplied_axis m hm imag h0 h1
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0 _)
  apply sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_right (hc j (Nat.le_of_lt_succ (mem_range.mp hj))) (pow_nonneg h0 j)

#print axioms Rational.test_sound
#print axioms Upper.verified
#print axioms endpoints
#print axioms supplied_negative
#print axioms supplied_axis
#print axioms supplied_axis_of_coefficients
end Williamson.Bernstein
