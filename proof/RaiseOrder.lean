import TripleJump
import Grading
import Merge
import Shift

/-!
Exact order raising on rooted trees. Lower coordinates agree, so propagation
of a leading defect through the next block is additive. Reflection eliminates
even-degree defects. The triple jump eliminates the intervening odd degree.
-/
namespace Williamson.Composition
open Certificate.Enumeration
noncomputable section
set_option maxHeartbeats 1000000
variable {ds : List ℝ} {p : ℕ}

theorem coord_diag (b : Bool) (s : ℝ) (t : Tree) : coord b (diag s) t = exactAt s t := by
  cases b <;> rfl

def Along (q : Pair) (s : ℝ) (p : ℕ) : Prop :=
  ∀ (b : Bool) (t : Tree), vertices t ≤ p → coord b q t = exactAt s t

theorem along_step (he : Exact ds p) {q : Pair} {s : ℝ} (hq : Along q s p) (h : ℝ) :
    Along (walk ds h q) (s+h) p := by
  intro b t ht
  have hp := propagate ds h (r := diag s) (p := p)
    (fun c u hu => (hq c u hu).trans (coord_diag c s u).symm)
    b t (Nat.le_succ_of_le ht)
  rw [hq b t ht, coord_diag, sub_self, sub_eq_zero] at hp
  exact hp.trans (he s h b t ht)

theorem along_diag (p : ℕ) (s : ℝ) : Along (diag s) s p :=
  fun b t _ => coord_diag b s t

theorem add_error (he : Exact ds p) {q : Pair} {s : ℝ} (hq : Along q s p)
    (h : ℝ) (b : Bool) (t : Tree) (ht : vertices t = p+1) :
    coord b (walk ds h q) t - exactAt (s+h) t =
      (coord b q t - exactAt s t) + h ^ (p+1) * defect ds b t := by
  have hp := propagate ds h (r := diag s) (p := p)
    (fun c u hu => (hq c u hu).trans (coord_diag c s u).symm) b t ht.le
  rw [coord_diag] at hp
  have hs := shift_defect he s h b t ht.le
  rw [scale_defect, ht] at hs
  exact (sub_add_sub_cancel _ (coord b (walk ds h (diag s)) t) _).symm.trans
    (congrArg₂ (· + ·) hp hs)

/-- A palindrome followed by its time reverse is the identity. In even
degree the two leading errors are equal, so each must vanish. -/
theorem reflect (he : Exact ds p) (hsym : ds.reverse = ds) (hp : Even (p+1)) :
    Exact ds (p+1) := by
  intro s h b t ht
  rcases Nat.lt_or_eq_of_le ht with lt | eq
  · exact he s h b t (Nat.le_of_lt_succ lt)
  have hback := reverse_walk ds h (diag s)
  rw [hsym] at hback
  have hf := add_error he (along_diag p s) h b t eq
  have hb := add_error he (along_step he (along_diag p s) h) (-h) b t eq
  rw [hback,coord_diag,add_neg_cancel_right,hp.neg_pow] at hb
  rw [coord_diag] at hf
  linarith only [hf,hb]

theorem cancel_leading (he : Exact ds p) (c : Scales (p+1)) (hp : Odd (p+1)) :
    Exact (triple ds c.a c.b) (p+1) := by
  intro s h b t ht
  rw [walk_triple]
  have es : s + h*c.a + h*c.b + h*c.a = s+h := by
    calc
      _ = s+h*(c.a+c.b+c.a) := by ring
      _ = _ := by rw [c.sum,mul_one]
  have h1 := along_step he (along_diag p s) (h*c.a)
  have h2 := along_step he h1 (h*c.b)
  rw [← es]
  rcases Nat.lt_or_eq_of_le ht with lt | eq
  · exact along_step he h2 (h*c.a) b t (Nat.le_of_lt_succ lt)
  have u := add_error he (along_diag p s) (h*c.a) b t eq
  have v := add_error he h1 (h*c.b) b t eq
  have w := add_error he h2 (h*c.a) b t eq
  rw [coord_diag, sub_self, zero_add] at u
  apply sub_eq_zero.mp
  rw [w,v,u,mul_pow,mul_pow]
  calc
    _ = h^(p+1) * (c.a^(p+1) + c.b^(p+1) + c.a^(p+1)) * defect ds b t := by ring
    _ = 0 := by rw [c.cancel hp, mul_zero, zero_mul]

theorem exact_factors (k : ℕ) : Exact (factors k) (2*(k+1)) := by
  induction k with
  | zero =>
    exact reflect strang_one (palindrome 0) (even_two_mul 1)
  | succ k ih =>
    rw [show 2*(k+1+1) = 2*(k+1)+1+1 by omega]
    exact reflect (cancel_leading ih (scales k) ⟨k+1,rfl⟩)
      (palindrome (k+1)) ⟨k+1+1,by omega⟩

theorem factors_good (k : ℕ) : Good (factors k) := by
  induction k with
  | zero => exact good_one
  | succ k ih => exact good_triple ih (scales k).outer (scales k).inner (scales k).seam

def method (k : ℕ) := mergedCoefficients (factors k)

theorem all_orders (k : ℕ) :
    (method k).length = 2 * 3^k ∧ ((method k).head?.getD (0,0)).1 = 0 ∧
    ∀ t : Tree, vertices t ≤ 2*(k+1) →
      (run treeForce (method k)).z t = 1 / (factorial t : ℝ) := by
  obtain ⟨hl,hz,hm⟩ := merged_data (factors_good k)
  refine ⟨hl.trans (congrArg (2 * ·) (factor_count _)),hz,?_⟩
  intro t ht
  rw [method, hm]
  have he := exact_factors k 0 1 false t ht
  rw [zero_add, exactAt, one_pow] at he
  exact he

#print axioms exact_factors
#print axioms all_orders
end
end Williamson.Composition
