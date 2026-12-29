import Replay
namespace Williamson.Certificate
set_option maxHeartbeats 2000000
def counts : List (Nat × Nat) :=
  [(1,1),(2,2),(4,4),(8,8),(17,17),(37,35),(85,76),(200,164),
   (486,362),(1205,803),(3047,1808)]

/-- Check consecutive size boundaries, canonical child order and structural uniqueness. -/
def shapeOK :=
  let stats := metadata table
  table.size == 3047 &&
  (List.range table.size).all (fun i =>
    let m := kids table i
    (m == sorted m) && m.all (fun j => j < i) &&
    (i == 0 || (let u := (stats[i-1]?.getD (0,0)).1
                let v := (stats[i]?.getD (0,0)).1
                decide (u < v ∨ (u = v ∧ kids table (i-1) < m))))) &&
  (List.range 11).all (fun i =>
    (stats.toList.filter (fun a => a.1 ≤ i+1)).length == (counts[i]?.getD (0,0)).1)

theorem table_valid : shapeOK = true := by native_decide
theorem exact_checked : targetsOK = true := by native_decide
theorem all_checked : counts.all (fun a => validator a.1 a.2) = true := by native_decide

theorem order_reduction {n r : Nat} (h : (n,r) ∈ counts) (cs : List (ℝ × ℝ)) :
    (keep n).length = r ∧ (keep n).eraseDups.length = r ∧
    ((∀ j ∈ keep n, (run (force table) cs).z j = exactR j) ↔
      (∀ j < n, (run (force table) cs).z j = exactR j)) := by
  have hv : validator n r = true := List.all_eq_true.mp all_checked (n,r) h
  have he := recovers exact_checked hv cs
  simp only [validator,Bool.and_eq_true,beq_iff_eq] at hv
  exact ⟨hv.1.1.1,hv.1.1.2,he⟩

theorem order_eleven (cs : List (ℝ × ℝ)) :
    (keep 3047).length = 1808 ∧ (keep 3047).eraseDups.length = 1808 ∧
    ((∀ j ∈ keep 3047, (run (force table) cs).z j = exactR j) ↔
      (∀ j < 3047, (run (force table) cs).z j = exactR j)) :=
  order_reduction (n:=3047) (r:=1808) (by decide) cs

#print axioms recovers
#print axioms order_eleven
end Williamson.Certificate
