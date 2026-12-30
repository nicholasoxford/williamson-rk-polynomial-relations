import Composition
import Mathlib.Tactic.Linarith

/-!
The real scales of the triple jump and its implementation by a palindromic
list of Strang factors. The positive root is chosen in the open interval
(1,2), so the middle scale is negative and neither merge can vanish.
-/
namespace Williamson.Composition
open Certificate.Enumeration
noncomputable section

theorem real_root {n : ℕ} (hn : 1 < n) : ∃ r : ℝ, 1 < r ∧ r < 2 ∧ r^n = 2 := by
  have h : (2 : ℝ) < 2^n := by
    simpa only [pow_one] using pow_lt_pow_right₀ (show (1 : ℝ) < 2 by norm_num) hn
  have hx : (2 : ℝ) ∈ Set.Icc ((1 : ℝ)^n) ((2 : ℝ)^n) := by
    rw [one_pow]
    exact ⟨by norm_num, h.le⟩
  obtain ⟨r,⟨ha,hb⟩,hr⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num)
    (continuous_id.pow n).continuousOn hx
  change r^n = 2 at hr
  refine ⟨r,lt_of_le_of_ne ha ?_,lt_of_le_of_ne hb ?_,hr⟩
  · intro e
    rw [← e, one_pow] at hr
    norm_num at hr
  · intro e
    rw [e] at hr
    exact (ne_of_gt h) hr

structure Scales (n : ℕ) where
  a : ℝ
  b : ℝ
  root : ℝ
  range : 1 < root ∧ root < 2
  power : root ^ n = 2
  first : a = 1 / (2 - root)
  middle : b = -root * a

def scales (k : ℕ) : Scales (2*(k+1)+1) :=
  let hh := real_root (n := 2*(k+1)+1) (by omega)
  let r := hh.choose
  let a := 1 / (2-r)
  ⟨a,-r*a,r,⟨hh.choose_spec.1,hh.choose_spec.2.1⟩,hh.choose_spec.2.2,rfl,rfl⟩

namespace Scales
variable {n : ℕ} (c : Scales n)

theorem sum : c.a + c.b + c.a = 1 := by
  rw [c.middle, show c.a + -c.root * c.a + c.a = (2-c.root)*c.a by ring, c.first]
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr c.range.2.ne')

theorem cancel (hn : Odd n) : c.a ^ n + c.b ^ n + c.a ^ n = 0 := by
  rw [c.middle, mul_pow, hn.neg_pow, c.power]
  ring

theorem outer : c.a ≠ 0 := by
  rw [c.first]
  exact div_ne_zero one_ne_zero (sub_ne_zero.mpr c.range.2.ne')

theorem inner : c.b ≠ 0 := by
  rw [c.middle]
  exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one c.range.1))) c.outer

theorem seam : c.a + c.b ≠ 0 := by
  rw [c.middle, show c.a + -c.root * c.a = (1-c.root) * c.a by ring]
  exact mul_ne_zero (sub_ne_zero.mpr c.range.1.ne) c.outer
end Scales

/-- Level zero is a single Strang step, of order two. -/
def factors : ℕ → List ℝ
  | 0 => [1]
  | k+1 => triple (factors k) (scales k).a (scales k).b

theorem factor_count (k : ℕ) : (factors k).length = 3^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [factors, triple, List.length_append, List.length_append]
    simp only [List.length_map, ih, pow_succ]
    omega

theorem palindrome (k : ℕ) : (factors k).reverse = factors k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [factors, triple, List.reverse_append, ← List.map_reverse, ih, List.append_assoc]

theorem walk_triple (ds : List ℝ) (a b h : ℝ) (q : Pair) :
    walk (triple ds a b) h q = walk ds (h*a) (walk ds (h*b) (walk ds (h*a) q)) := by
  simp only [triple,walk,List.foldl_append,List.foldl_map,mul_assoc]

private theorem at_least_two (ts : List Tree) (he : ts ≠ []) : 1 < vertices (.node ts) := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    have hp : 0 < vertices t := by cases t; rw [vertices]; omega
    rw [vertices,List.map_cons,List.sum_cons]
    omega

theorem strang_one : Exact [1] 1 := by
  intro s h b t ht
  cases t with
  | node ts =>
    have hz : ts = [] := by
      by_contra he
      exact (Nat.not_lt_of_le ht) (at_least_two ts he)
    subst ts
    cases b <;>
      simp [walk,coord,strang,kick,drift,diag,exactAt,treeForce,childrenProduct,
        factorial,vertices]
    ring

#print axioms scales
#print axioms strang_one
end
end Williamson.Composition
