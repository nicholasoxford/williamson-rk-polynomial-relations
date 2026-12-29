import Shear
import Enumeration
import ShortPoly

/-!
Evaluate an alternating shear method in the sparse polynomial ring. We need
all 37 rows through order six, and only the linear chain at order seven.
The indices of the original tree table are retained throughout.
-/
namespace Williamson.Short
open Certificate

noncomputable def scheme (avg : Bool) (ds : List ℝ) : List (ℝ × ℝ) :=
  if avg then Shear.averaged ds else Shear.coefficients ds

theorem length_scheme (avg : Bool) (ds : List ℝ) : (scheme avg ds).length = ds.length := by
  unfold scheme
  split
  · exact Shear.length_averaged ds
  · exact Shear.length_coefficients ds

theorem first_zero (avg : Bool) (ds : List ℝ) : ((scheme avg ds).headD (0,0)).1 = 0 := by
  match ds with
  | [] => cases avg <;> rfl
  | [d] => cases avg <;> change - (0 : ℝ) / d = 0 <;> simp
  | d :: e :: ds => cases avg <;> change - (0 : ℝ) / d = 0 <;> simp

private def tabulate (f : ℕ → P) : Array P :=
  Array.ofFn fun i : Fin 85 => if i.val < 37 ∨ i.val = 84 then f i.val else []

private theorem get_tabulate (f : ℕ → P) (j : ℕ) (hj : j < 37 ∨ j = 84) :
    (tabulate f)[j]?.getD [] = f j := by
  have h : j < (tabulate f).size := by
    rw [tabulate, Array.size_ofFn]
    omega
  rw [Array.getElem?_eq_getElem h, Option.getD_some]
  simp only [tabulate, Array.getElem_ofFn, if_pos hj]

private def productP (z : Array P) : List ℕ → P
  | [] => constant 1
  | [j] => z[j]?.getD []
  | j :: k :: js => times (z[j]?.getD []) (productP z (k :: js))

private def moveP (q : Array P × Array P) (d : P) : Array P × Array P :=
  (q.2, tabulate fun j =>
    plus (q.1[j]?.getD []) (times d (productP q.2 (kids table j))))

def outputPolys (avg : Bool) (ds : List P) : Array P :=
  let init := tabulate (fun _ => [])
  let q := ds.foldl moveP (init, init)
  if avg then tabulate fun j =>
    times (constant (1/2)) (plus (q.1[j]?.getD []) (q.2[j]?.getD []))
  else q.2

def result (avg : Bool) (ds : List P) (j : ℕ) : P :=
  (outputPolys avg ds)[j]?.getD []

private theorem short_child {i j : ℕ} (hi : i < 37 ∨ i = 84) (hj : j ∈ kids table i) :
    j < 37 := by
  have h : (List.range 37 ++ [84]).all (fun a =>
      (kids table a).all (fun b => decide (b < 37))) = true := by
    native_decide
  have hmem : i ∈ List.range 37 ++ [84] := by
    simpa only [List.mem_append, List.mem_range, List.mem_singleton] using hi
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i hmem) j hj)

private def Agrees (x : ℕ → ℝ) (w : Array P) (z : ℕ → ℝ) : Prop :=
  ∀ j, j < 37 ∨ j = 84 → value x (w[j]?.getD []) = z j

private theorem product_sound {x : ℕ → ℝ} {w : Array P} {z : ℕ → ℝ}
    (hz : Agrees x w z) (js : List ℕ) (hjs : ∀ j ∈ js, j < 37) :
    value x (productP w js) = mon z js := by
  induction js with
  | nil => simp [productP, value_constant, mon]
  | cons j js ih =>
    have hj := hz j (Or.inl (hjs j (List.mem_cons_self ..)))
    have ht := ih (fun k h => hjs k (List.mem_cons_of_mem _ h))
    cases js with
    | nil => simpa only [productP, mon, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one] using hj
    | cons k ks =>
      rw [productP, value_times, hj, ht]
      simp only [mon, List.map_cons, List.prod_cons]

private theorem fold_sound (x : ℕ → ℝ) (ds : List P)
    (q : Array P × Array P) (z : (ℕ → ℝ) × (ℕ → ℝ))
    (hu : Agrees x q.1 z.1) (hv : Agrees x q.2 z.2) :
    Agrees x (ds.foldl moveP q).1
        ((ds.map (value x)).foldl (Shear.move (force table)) z).1 ∧
    Agrees x (ds.foldl moveP q).2
        ((ds.map (value x)).foldl (Shear.move (force table)) z).2 := by
  induction ds generalizing q z with
  | nil => exact ⟨hu, hv⟩
  | cons d ds ih =>
    simp only [List.map_cons, List.foldl_cons]
    refine ih _ _ hv ?_
    intro j hj
    simp only [moveP, Shear.move, get_tabulate _ j hj, value_plus, value_times,
      hu j hj, force]
    rw [product_sound hv _ (fun _ hk => short_child hj hk)]

theorem result_sound (avg : Bool) (ds : List P) (x : ℕ → ℝ)
    (hn : Shear.Nonzero (ds.map (value x))) (j : ℕ) (hj : j < 37 ∨ j = 84) :
    value x (result avg ds j) =
      (run (force table) (scheme avg (ds.map (value x)))).z j := by
  let init := tabulate (fun _ => [])
  let z : ℕ → ℝ := fun _ => 0
  have he : Agrees x init z := by
    intro i hi
    unfold init
    rw [get_tabulate _ i hi]
    simp [value, z]
  obtain ⟨hu, hv⟩ := fold_sound x ds (init, init) (z, z) he he
  cases avg with
  | false =>
    exact (hv j hj).trans (congrFun (Shear.direct_output (force table) z _ hn).symm j)
  | true =>
    refine Eq.trans ?_ (congrFun (Shear.averaged_output (force table) z _ hn).symm j)
    unfold init at hu hv
    simp only [result, outputPolys, if_true, get_tabulate _ j hj, value_times,
      value_constant, value_plus, hu j hj, hv j hj, Shear.mean, Shear.trajectory,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    ring

#print axioms length_scheme
#print axioms first_zero
#print axioms result_sound
end Williamson.Short
