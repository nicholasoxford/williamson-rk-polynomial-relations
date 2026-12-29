import Convolution

/-! Cancellation of low powers in the imaginary-axis product. -/
namespace Williamson.Scalar
open Finset

def Chain (p : ℕ) (v : ℕ → ℝ) : Prop := ∀ j ≤ p, v j = 1 / (j.factorial : ℝ)

private theorem diagonal (s : ℕ) (imag : Bool) (v : ℕ → ℝ) (k : ℕ)
    (hk : index imag k ≤ s) :
    conv s imag v k =
      ∑ i ∈ range (index imag k + 1),
        (-1 : ℝ) ^ parity imag k (index imag k - i) * (v i * v (index imag k - i)) := by
  unfold conv
  have hz : ∀ i ∈ range (s+1), i ∉ range (index imag k + 1) →
      (∑ j ∈ range (s+1), term imag k v i j) = 0 := by
    intro i _ hi
    rw [mem_range] at hi
    apply sum_eq_zero
    intro j _
    exact if_neg (by omega)
  rw [← sum_subset (range_mono (Nat.succ_le_succ hk)) hz]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [sum_eq_single_of_mem (index imag k - i) (mem_range.mpr (by omega))]
  · simp only [term, Nat.add_sub_of_le hi', if_true, neg_one_pow_eq_ite, Nat.even_iff]
    split <;> ring
  · intro j _ hj
    exact if_neg (by omega)

theorem conv_zero {p : ℕ} {v : ℕ → ℝ} (h : Chain p v) (s : ℕ) (imag : Bool) :
    conv s imag v 0 = 1 := by
  rw [diagonal s imag v 0 (by cases imag <;> simp [index])]
  cases imag <;> simp [index, parity, h 0 (by omega)]

theorem conv_cancel {p s k : ℕ} {v : ℕ → ℝ} (h : Chain p v) (hp : p ≤ s)
    (hk : 0 < k) (hkp : 2*k ≤ p) :
    conv s true v k = 0 := by
  rw [diagonal s true v k (show 2*k ≤ s by omega)]
  simp only [index, parity, if_true]
  let n := 2*k
  have hn : 0 < n := by unfold n; omega
  have hp' : n ≤ p := hkp
  calc
    _ = (-1 : ℝ)^k / (n.factorial : ℝ) *
        (∑ i ∈ range (n + 1), (1 : ℝ)^i * (-1)^(n-i) * (n.choose i : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      have hv := h i (hi'.trans hp')
      have hw := h (n-i) ((Nat.sub_le _ _).trans hp')
      have hf : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n-i).factorial : ℝ) = n.factorial :=
        by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
      have a : (0 : ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
      have b : (0 : ℝ) < (n-i).factorial := by exact_mod_cast Nat.factorial_pos (n-i)
      have c : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      change (-1 : ℝ)^(k + (n-i)) * (v i * v (n-i)) = _
      rw [hv,hw,pow_add,one_pow]
      field_simp
      rw [← hf]
      ring
    _ = 0 := by rw [← add_pow, add_neg_cancel, zero_pow hn.ne', mul_zero]

theorem low_sum {p s e : ℕ} {v : ℕ → ℝ} (h : Chain p v) (hp : p ≤ s)
    (imag : Bool) (he : e = if imag then p/2 + 1 else 1) (u : ℝ) :
    (∑ k ∈ range e, conv s imag v k * u ^ k) = 1 := by
  have hz : 0 < e := by rw [he]; split <;> omega
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hz)]
  · rw [conv_zero h, pow_zero, mul_one]
  · intro k hmem hne
    have hm := mem_range.mp hmem
    cases imag
    · simp only [Bool.false_eq_true, if_false] at he
      omega
    · simp only [if_true] at he
      rw [conv_cancel h hp (by omega) (by omega), zero_mul]

#print axioms conv_cancel
#print axioms low_sum
end Williamson.Scalar
