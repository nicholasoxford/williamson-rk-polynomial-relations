import ShortPoly
import ShortData
import Enumeration

/-! A direct polynomial witness for all 37 residuals as combinations of
the fixed point equations in the normalized parameters. -/
namespace Williamson.Short
open Certificate
set_option maxHeartbeats 1500000
variable {d : ℕ}

def sumP : List P → P
  | [] => []
  | p :: ps => plus p (sumP ps)

def relation (w : Witness d) (j : ℕ) : P :=
  sumP ((List.finRange d).map fun i =>
    times (w.Q j i) (plus (variableP i.val) (times (constant (-1)) (w.T i))))

def residual (out : Array P) (j : ℕ) : P :=
  plus (out[j]?.getD []) (constant (-exactQ j))

def relationsOK (w : Witness d) (out : Array P) : Bool :=
  (List.range 37).all fun j => same (residual out j) (relation w j)

theorem sum_zero (x : ℕ → ℝ) (ps : List P) (hz : ∀ p ∈ ps, value x p = 0) :
    value x (sumP ps) = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [sumP,value_plus,hz p (by simp),ih (fun q hq => hz q (by simp [hq])),add_zero]

theorem relation_zero {w : Witness d} {x : Fin d → ℝ}
    (hx : ∀ i, x i = value (coord x) (w.T i)) (j : ℕ) :
    value (coord x) (relation w j) = 0 := by
  apply sum_zero
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  rw [value_times,value_plus,value_variableP,value_times,value_constant]
  have he : coord x i.val = x i := by simp [coord]
  rw [he,hx i,Rat.cast_neg,Rat.cast_one,neg_one_mul,add_neg_cancel,mul_zero]

theorem residual_eval (x : ℕ → ℝ) (out : Array P) (j : ℕ) :
    value x (residual out j) = value x (out[j]?.getD []) - exactR j := by
  rw [residual,value_plus,value_constant,Rat.cast_neg,sub_eq_add_neg]
  rfl

theorem targets {w : Witness d} {out : Array P} (ht : relationsOK w out)
    {x : Fin d → ℝ} (hx : ∀ i, x i = value (coord x) (w.T i)) (j : ℕ) (hj : j < 37) :
    value (coord x) (out[j]?.getD []) = exactR j := by
  have e := same_sound (List.all_eq_true.mp ht j (List.mem_range.mpr hj)) (coord x)
  rw [residual_eval,relation_zero hx] at e
  exact sub_eq_zero.mp e

#print axioms targets
end Williamson.Short
