import GeneralOrder
import RaiseOrder
import NextChain

/-!
Yoshida recursion on the duplicated system of Blanes and Escorihuela-Tomàs.
The first five triple jumps give a Williamson example of exact order twelve.
Appending zero stages gives an order-eleven target witness at 905 stages.
-/
namespace Williamson.Composition
open Certificate Certificate.Enumeration Certificate.Sufficiency
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1500000

theorem classical_all (k : ℕ) :
    (method k).length = 2 * 3^k ∧ ((method k).head?.getD (0,0)).1 = 0 ∧
    OneStep ∞ (2*(k+1)) (method k) := by
  obtain ⟨hl,ha,he⟩ := all_orders k
  exact ⟨hl,ha,(Planar.smooth_all _ _).2 he⟩

theorem order_twelve :
    (method 5).length = 486 ∧ ((method 5).head?.getD (0,0)).1 = 0 ∧
    OneStep ∞ 12 (method 5) := classical_all 5

theorem exact_twelve :
    (method 5).length = 486 ∧ ((method 5).head?.getD (0,0)).1 = 0 ∧
    OneStep ∞ 12 (method 5) ∧ ¬ OneStep ∞ 13 (method 5) := by
  obtain ⟨hl,ha,he⟩ := order_twelve
  refine ⟨hl,ha,he,fun h13 => next_chain ?_⟩
  have h := (Planar.smooth_all _ _).1 h13 (chain 12) (by rw [chain_vertices])
  rw [method, (merged_data (factors_good 5)).2.2] at h
  exact h

theorem trailing_zero (q : State Tree ℝ) (m : ℕ) :
    ((List.replicate m (0,0)).foldl (stage treeForce) q).z = q.z := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp [stage]

def padded (k m : ℕ) := method k ++ List.replicate m (0,0)

theorem padded_order (k m : ℕ) :
    (padded k m).length = 2 * 3^k + m ∧ ((padded k m).head?.getD (0,0)).1 = 0 ∧
    ∀ t : Tree, vertices t ≤ 2*(k+1) →
      (run treeForce (padded k m)).z t = 1 / (factorial t : ℝ) := by
  obtain ⟨hl,ha,he⟩ := all_orders k
  refine ⟨by rw [padded,List.length_append,hl,List.length_replicate],?_,?_⟩
  · have hp : 0 < 2*3^k := by positivity
    unfold padded
    cases hm : method k with
    | nil => rw [hm,List.length_nil] at hl; omega
    | cons c cs => rw [hm] at ha; exact ha
  · intro t ht
    rw [run,padded,List.foldl_append,trailing_zero]
    exact he t ht

/-- This proves attainment. Surjectivity of the derivative at this particular
method is not needed and is not asserted. -/
theorem target_905 :
    (padded 5 419).length = 905 ∧ ((padded 5 419).head?.getD (0,0)).1 = 0 ∧
    ∀ t : Tree, vertices t ≤ 11 →
      (run treeForce (padded 5 419)).z t = 1 / (factorial t : ℝ) := by
  obtain ⟨hl,hz,ht⟩ := padded_order 5 419
  exact ⟨hl,hz,fun t h => ht t (h.trans (by decide))⟩

theorem retained_905 :
    ∀ j ∈ keep 3047, (run (force table) (padded 5 419)).z j = exactR j :=
  (tree_reduction (p := 11) (n := 3047) (r := 1808) (by decide) _).2.2.mpr target_905.2.2

#print axioms classical_all
#print axioms order_twelve
#print axioms exact_twelve
#print axioms target_905
#print axioms retained_905
end
end Williamson.Composition
