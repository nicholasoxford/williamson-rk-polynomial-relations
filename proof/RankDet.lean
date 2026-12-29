import RankKernel
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Williamson.Rank
set_option maxHeartbeats 800000

abbrev F := ZMod modulus
variable {r : ℕ}

/-- Interpret every natural number in the quotient ring. No primality
hypothesis is used in this computation. -/
def matrix (a : Square r) : Matrix (Fin r) (Fin r) F :=
  Matrix.of fun i j => (a[i][j] : F)

theorem get_ofFn {α : Type} (f : Fin r → α) (i : Fin r) : (Vector.ofFn f)[i] = f i :=
  Vector.getElem_ofFn (f := f) i.isLt

theorem get_replicate {α : Type} (x : α) (i : Fin r) : (Vector.replicate r x)[i] = x :=
  Vector.getElem_replicate (a := x) i.isLt

theorem det_step (a : Square (r+1)) (u : ℕ) (hu : a[0][0] * u % modulus = 1) :
    (matrix a).det = (a[0][0] : F) * (matrix (next a u)).det := by
  let A := matrix a
  let c : Fin (r+1) → F := fun i => if i = 0 then 0 else -(A i 0 * u)
  let B : Matrix (Fin (r+1)) (Fin (r+1)) F :=
    Matrix.of fun i j => A i j + c i * A 0 j
  have hz : c 0 = 0 := by simp [c]
  have he : B.det = A.det := Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 hz (fun _ _ => rfl)
  have hi : (u : F) * A 0 0 = 1 := by
    change (u : F) * (a[0][0] : F) = 1
    rw [mul_comm, ← Nat.cast_mul, ← ZMod.natCast_mod, hu, Nat.cast_one]
  have hb : ∀ i, i ≠ 0 → B i 0 = 0 := by
    intro i hn
    change A i 0 + c i * A 0 0 = 0
    simp only [c, if_neg hn, neg_mul, mul_assoc, hi, mul_one, add_neg_cancel]
  have hs : B.submatrix Fin.succ Fin.succ = matrix (next a u) := by
    ext i j
    change A i.succ j.succ + c i.succ * A 0 j.succ = _
    simp only [c, if_neg (Fin.succ_ne_zero _), A, matrix, Matrix.of_apply, next,
      get_ofFn, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (Nat.mod_lt _ (by decide : 0 < modulus)).le, ZMod.natCast_self, zero_sub]
    rfl
  change A.det = _
  rw [← he, Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · rw [Fin.succAbove_zero, hs]
    have h00 : B 0 0 = (a[0][0] : F) := by
      change A 0 0 + c 0 * A 0 0 = _
      rw [hz, zero_mul, add_zero]
      rfl
    simp [h00]
  · intro i _ hn
    rw [hb i hn, mul_zero, zero_mul]
  · simp

/-- A nonzero return value is the determinant times the initial accumulator. -/
theorem gauss_sound (a : Square r) (d : ℕ) (hne : gauss r a d ≠ 0) :
    (gauss r a d : F) = (d : F) * (matrix a).det := by
  induction r generalizing d with
  | zero => simp [gauss, Matrix.det_isEmpty]
  | succ r ih =>
    rw [gauss] at hne ⊢
    split at hne
    · rename_i h
      rw [if_pos h, ih _ _ hne, ZMod.natCast_mod, Nat.cast_mul, mul_assoc, det_step a _ h]
    · exact False.elim (hne rfl)

#print axioms gauss_sound
end Williamson.Rank
