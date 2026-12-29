import ScalarStep
import Convolution

/-! Real and imaginary axis expansions of the squared modulus. -/

namespace Williamson.Scalar
open Finset
open scoped ComplexConjugate

noncomputable def frequency (imag : Bool) (y : ℝ) : ℂ :=
  if imag then y * Complex.I else -(y : ℂ)

noncomputable def argument (imag : Bool) (y : ℝ) : ℝ := if imag then y ^ 2 else y

def top (s : ℕ) (imag : Bool) := if imag then s else 2*s

private theorem signed_term (imag : Bool) (k : ℕ) (v : ℕ → ℝ) (i j : ℕ)
    (h : i+j = index imag k) :
    term imag k v i j = (-1 : ℝ) ^ parity imag k j * (v i * v j) := by
  simp only [term, if_pos h, neg_one_pow_eq_ite, Nat.even_iff]
  split <;> ring

private theorem imag_re (a b y : ℝ) (i j : ℕ) :
    ((a * ((y : ℂ) * Complex.I) ^ i) * conj (b * ((y : ℂ) * Complex.I) ^ j)).re =
      (a * b * y ^ (i+j) * (-1)^j) * (Complex.I ^ (i+j)).re := by
  have e : (a * ((y : ℂ) * Complex.I) ^ i) * conj (b * ((y : ℂ) * Complex.I) ^ j) =
      ((a * b * y ^ (i+j) * (-1)^j : ℝ) : ℂ) * Complex.I ^ (i+j) := by
    rw [map_mul, map_pow, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, neg_eq_neg_one_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, pow_add, mul_pow]
    ring
  rw [e, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem imag_even (k : ℕ) : (Complex.I ^ (2*k)).re = (-1 : ℝ)^k := by
  rw [pow_mul, Complex.I_sq]
  exact congrArg Complex.re (show (-1 : ℂ)^k = ((-1 : ℝ)^k : ℝ) by simp)

private theorem imag_odd (k : ℕ) : (Complex.I ^ (2*k+1)).re = 0 := by
  rw [pow_succ, pow_mul, Complex.I_sq]
  rw [show (-1 : ℂ)^k = (((-1 : ℝ)^k : ℝ) : ℂ) by simp]
  simp only [Complex.mul_re, Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero]

private theorem pair_expansion (s : ℕ) (imag : Bool) (v : ℕ → ℝ) (y : ℝ)
    (i j : ℕ) (hi : i ≤ s) (hj : j ≤ s) :
    ((v i * frequency imag y ^ i) * conj (v j * frequency imag y ^ j)).re =
    ∑ k ∈ range (top s imag + 1), term imag k v i j * argument imag y ^ k := by
  cases imag with
  | false =>
    rw [sum_eq_single_of_mem (i+j) (mem_range.mpr (by simp [top]; omega))]
    · rw [signed_term _ _ _ _ _ rfl]
      have e : (v i * frequency false y ^ i) * conj (v j * frequency false y ^ j) =
          ((v i * v j * (-y)^(i+j) : ℝ) : ℂ) := by
        simp [frequency, pow_add]
        ring
      rw [e, Complex.ofReal_re, neg_eq_neg_one_mul y, mul_pow]
      simp only [parity, argument, Bool.false_eq_true, if_false]
      ring
    · intro k _ hk
      simp [term, index, Ne.symm hk]
  | true =>
    simp only [frequency, if_true, imag_re, argument]
    by_cases h : (i+j) % 2 = 0
    · let k := (i+j)/2
      have he : i+j = 2*k := by unfold k; omega
      have hk : k ∈ range (top s true + 1) := mem_range.mpr (by simp [top]; omega)
      rw [sum_eq_single_of_mem k hk, signed_term _ _ _ _ _ he, he, imag_even]
      · simp only [parity, if_true, pow_add, pow_mul]
        ring
      · intro l _ hl
        have hne : i+j ≠ 2*l := by omega
        simp [term, index, hne]
    · have he : i+j = 2*((i+j)/2)+1 := by omega
      rw [he, imag_odd, mul_zero]
      symm
      apply sum_eq_zero
      intro k _
      have hne : i+j ≠ 2*k := by omega
      simp [term, index, hne]

theorem norm_sq_series (s : ℕ) (imag : Bool) (v : ℕ → ℝ) (y : ℝ) :
    ‖stablePoly s v (frequency imag y)‖ ^ 2 =
      ∑ k ∈ range (top s imag + 1), conv s imag v k * argument imag y ^ k := by
  rw [Complex.sq_norm, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
  unfold stablePoly conv
  rw [map_sum, sum_mul]
  simp_rw [mul_sum, Complex.re_sum, sum_mul]
  rw [sum_comm (s := range (top s imag + 1))]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm (s := range (top s imag + 1))]
  apply sum_congr rfl
  intro j hj
  exact pair_expansion s imag v y i j
    (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))

#print axioms norm_sq_series
end Williamson.Scalar
