import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Power-to-Bernstein conversion and a sign criterion on a closed real interval.
The conversion holds algebraically, and midpoint subdivision is exact.
The sign hypotheses are on real coefficients. Numerical enclosure of those coefficients
and their construction from a particular stability polynomial are separate steps.
-/

namespace Williamson.Bernstein
noncomputable section
open Finset

/-- The degree-d basis function on the unit interval. -/
def basis (d k : ℕ) (t : ℝ) : ℝ :=
  (d.choose k : ℝ) * t ^ k * (1 - t) ^ (d - k)

/-- Bernstein coefficients of the power polynomial after scaling its argument by L. -/
def converted (d : ℕ) (L : ℝ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), c j * L ^ j * (k.choose j : ℝ) / (d.choose j : ℝ)

/-- Evaluate a polynomial from its degree-d Bernstein coefficients. -/
def eval (d : ℕ) (b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (d + 1), b k * basis d k t

private theorem monomial {d j : ℕ} (hj : j ≤ d) (t : ℝ) :
    (∑ k ∈ range (d + 1), ((k.choose j : ℝ) / (d.choose j : ℝ)) * basis d k t) =
    t ^ j := by
  have h0 : (d.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  rw [show d + 1 = j + (d - j + 1) by omega, sum_range_add]
  have hz : (∑ k ∈ range j, ((k.choose j : ℝ) / (d.choose j : ℝ)) * basis d k t) = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]
  rw [hz, zero_add]
  calc
    _ = t ^ j * (∑ r ∈ range (d - j + 1),
        t ^ r * (1 - t) ^ (d - j - r) * ((d - j).choose r : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      have hr' := mem_range.mp hr
      have hc : (d.choose (j + r) : ℝ) * ((j + r).choose j : ℝ) =
          (d.choose j : ℝ) * ((d - j).choose r : ℝ) := by
        have hn := Nat.choose_mul (n := d) (k := j + r) (s := j) (by omega) (by omega)
        rw [Nat.add_sub_cancel_left] at hn
        exact_mod_cast hn
      unfold basis
      rw [pow_add, ← Nat.sub_sub]
      field_simp
      rw [mul_comm ((j + r).choose j : ℝ) _, hc]
      ring
    _ = t ^ j := by rw [← add_pow, show t + (1 - t) = 1 by ring, one_pow, mul_one]

/-- The conversion used by the axis certificates, including the endpoint cases. -/
theorem conversion (d : ℕ) (L : ℝ) (c : ℕ → ℝ) (t : ℝ) :
    eval d (converted d L c) t = ∑ j ∈ range (d + 1), c j * (L * t) ^ j := by
  unfold eval
  calc
    _ = ∑ k ∈ range (d + 1), ∑ j ∈ range (d + 1),
        c j * L ^ j * (((k.choose j : ℝ) / (d.choose j : ℝ)) * basis d k t) := by
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      unfold converted
      rw [sum_mul]
      refine Eq.trans ?_ (sum_subset (range_mono (show k + 1 ≤ d + 1 by omega)) ?_)
      · apply sum_congr rfl
        intro j _
        ring
      · intro j _ hj
        have hkj : k < j := by rw [mem_range] at hj; omega
        simp [Nat.choose_eq_zero_of_lt hkj]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have h := mem_range.mp hj
      rw [← mul_sum, monomial (Nat.le_of_lt_succ h), mul_pow, mul_assoc]

theorem eval_negative {d : ℕ} {b : ℕ → ℝ} {t : ℝ}
    (hb : ∀ k ≤ d, b k < 0) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    eval d b t < 0 := by
  have support : ∃ k ∈ range (d + 1), 0 < basis d k t := by
    rcases lt_or_eq_of_le h1 with h | h
    · refine ⟨0, by simp, ?_⟩
      simpa [basis] using pow_pos (sub_pos.mpr h) d
    · exact ⟨d, by simp, by simp [basis, h]⟩
  obtain ⟨k, hk, hp⟩ := support
  suffices eval d b t < ∑ _ ∈ range (d + 1), (0 : ℝ) by simpa using this
  apply sum_lt_sum
  · intro l hl
    apply mul_nonpos_of_nonpos_of_nonneg (hb l (Nat.le_of_lt_succ (mem_range.mp hl))).le
    have h : 0 ≤ 1 - t := sub_nonneg.mpr h1
    unfold basis
    positivity
  · exact ⟨k, hk, mul_neg_of_neg_of_pos (hb k (Nat.le_of_lt_succ (mem_range.mp hk))) hp⟩

/-! Exact subdivision, expressed in terms of real arrays of coefficients indexed
by natural numbers. Only the entries from zero to the stated degree are used. -/

/-- One row of the de Casteljau triangle at t. -/
def mix (t : ℝ) (b : ℕ → ℝ) (k : ℕ) := (1 - t) * b k + t * b (k + 1)

private theorem basis_step (d k : ℕ) (t : ℝ) :
    basis (d + 1) (k + 1) t = t * basis d k t + (1 - t) * basis d (k + 1) t := by
  unfold basis
  rw [Nat.choose_succ_succ', Nat.cast_add, Nat.succ_sub_succ_eq_sub, pow_succ t]
  by_cases hk : k < d
  · rw [show d - k = d - (k + 1) + 1 by omega, pow_succ (1 - t)]
    ring
  · rw [Nat.choose_eq_zero_of_lt (show d < k + 1 by omega), Nat.cast_zero]
    ring

private theorem eval_mix (d : ℕ) (b : ℕ → ℝ) (a t : ℝ) :
    eval d (mix a b) t =
      (1 - a) * eval d b t + a * eval d (fun k => b (k + 1)) t := by
  simp only [eval, mix, add_mul, mul_assoc, sum_add_distrib, mul_sum]

/-- Discarding the first row of the triangle preserves its final value. -/
theorem eval_succ (d : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    eval (d + 1) b t = eval d (mix t b) t := by
  have first : basis (d + 1) 0 t = (1 - t) * basis d 0 t := by
    simp [basis, pow_succ, mul_comm]
  have tail : (∑ k ∈ range (d + 1), b (k + 1) * basis d (k + 1) t) +
      b 0 * basis d 0 t = ∑ k ∈ range (d + 1), b k * basis d k t := by
    rw [← sum_range_succ' (fun k => b k * basis d k t), sum_range_succ _ (d + 1)]
    simp [basis]
  have step : ∀ k, b (k + 1) * basis (d + 1) (k + 1) t =
      t * (b (k + 1) * basis d k t) + (1 - t) * (b (k + 1) * basis d (k + 1) t) := by
    intro k
    rw [basis_step]
    ring
  rw [eval_mix]
  unfold eval
  rw [sum_range_succ' _ (d + 1), first]
  simp only [step, sum_add_distrib, ← mul_sum]
  rw [← tail]
  ring

/-- Left edge of the triangle obtained by iteratively applying mix. -/
def left (a : ℝ) (b : ℕ → ℝ) (k : ℕ) : ℝ := eval k b a

theorem eval_left (d : ℕ) (b : ℕ → ℝ) (a t : ℝ) :
    eval d (left a b) t = eval d b (a * t) := by
  induction d generalizing b with
  | zero => simp [eval, left, basis]
  | succ d ih =>
    have hm : mix t (left a b) = left a (mix (a * t) b) := by
      funext k
      unfold mix left
      rw [eval_succ, eval_mix]
      change _ = eval k (mix (a * t) b) a
      rw [eval_mix]
      ring
    rw [eval_succ, hm, ih, ← eval_succ]

/-- Reflection reverses the order of the coefficients. -/
def reverse (d : ℕ) (b : ℕ → ℝ) (k : ℕ) := b (d - k)

theorem eval_reverse (d : ℕ) (b : ℕ → ℝ) (t : ℝ) :
    eval d (reverse d b) t = eval d b (1 - t) := by
  unfold eval
  rw [← sum_range_reflect (fun k => b k * basis d k (1 - t)) (d + 1)]
  apply sum_congr rfl
  intro k hk
  have hkd := Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [reverse, basis, Nat.add_sub_cancel, Nat.choose_symm hkd,
    Nat.sub_sub_self hkd, sub_sub_cancel]
  ring

/-- Right edge of the triangle, ordered from the split point to the endpoint. -/
def right (d : ℕ) (a : ℝ) (b : ℕ → ℝ) :=
  reverse d (left (1 - a) (reverse d b))

theorem eval_right (d : ℕ) (b : ℕ → ℝ) (a t : ℝ) :
    eval d (right d a b) t = eval d b (a + (1 - a) * t) := by
  rw [right, eval_reverse, eval_left, eval_reverse]
  congr 1
  ring

/-- A real coefficient sign certificate on a finite binary subdivision.
Each branch uses the two de Casteljau edges at the midpoint. -/
inductive Verified (d : ℕ) : (ℕ → ℝ) → Prop
  | leaf {b} (neg : ∀ k ≤ d, b k < 0) : Verified d b
  | split {b} (l : Verified d (left (1/2) b)) (r : Verified d (right d (1/2) b)) :
      Verified d b

theorem Verified.negative {d : ℕ} {b : ℕ → ℝ} (cert : Verified d b)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : eval d b t < 0 := by
  induction cert generalizing t with
  | leaf neg => exact eval_negative neg h0 h1
  | split l r il ir =>
    rcases le_total t (1 / 2) with h | h
    · have hleft := il (t := 2 * t) (by linarith) (by linarith)
      rwa [eval_left, show 1 / 2 * (2 * t) = t by ring] at hleft
    · have hright := ir (t := 2 * t - 1) (by linarith) (by linarith)
      rwa [eval_right, show 1 / 2 + (1 - 1 / 2) * (2 * t - 1) = t by ring] at hright

theorem power_negative {d : ℕ} {L u : ℝ} {c : ℕ → ℝ}
    (hL : 0 < L) (hc : Verified d (converted d L c))
    (h0 : 0 ≤ u) (h1 : u ≤ L) : (∑ j ∈ range (d + 1), c j * u ^ j) < 0 := by
  have h := hc.negative (div_nonneg h0 hL.le) ((div_le_one hL).mpr h1)
  rwa [conversion, mul_div_cancel₀ u hL.ne'] at h

/-- Apply the sign certificate after factoring out a power at the origin.
For the real axis use u = -ξ and m = 1. For the imaginary axis use u = |ξ|²
and m = floor(p/2) + 1. The value a can be the modulus of the amplification. -/
theorem axis_bound {d : ℕ} {L u a : ℝ} {c : ℕ → ℝ} (m : ℕ)
    (hL : 0 < L) (hc : Verified d (converted d L c))
    (h0 : 0 ≤ u) (h1 : u ≤ L)
    (h : a ^ 2 - 1 = u ^ m * ∑ j ∈ range (d + 1), c j * u ^ j) :
    |a| ≤ 1 ∧ (0 < u → |a| < 1) := by
  have hs := power_negative hL hc h0 h1
  constructor
  · apply abs_le_of_sq_le_sq _ zero_le_one
    have hp := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h0 m) hs.le
    linarith
  · intro hu
    have hp := mul_neg_of_pos_of_neg (pow_pos hu m) hs
    rw [abs_lt]
    constructor <;> nlinarith

#print axioms conversion
#print axioms Verified.negative
#print axioms axis_bound

end
end Williamson.Bernstein
