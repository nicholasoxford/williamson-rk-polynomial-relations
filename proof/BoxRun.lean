import BoxJet
import BoxVerified

namespace Boxes.Validated
open Williamson Williamson.Certificate
noncomputable section
set_option maxHeartbeats 1000000
attribute [local irreducible] scale

variable {d : ℕ} {m : Method} {w : ℤ}

theorem prefix_ok {i : ℕ} (hi : i < 85) :
    (∀ j ∈ kids table i, j < 85) ∧ 0 < denom i := by
  have h := List.all_eq_true.mp prefix_valid i (List.mem_range.mpr hi)
  simpa only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using h

def StateCovers (u : Space d) (s : Space d → State Nat ℝ) (a : StateJ d) : Prop :=
  ∀ i : Fin 85, Covers u (fun v => (s v).z i.val) a[i].1 ∧
    Covers u (fun v => (s v).v i.val) a[i].2

variable {u : Space d} {s : Space d → State Nat ℝ} {a : StateJ d}

theorem StateCovers.get (h : StateCovers u s a) {j : ℕ} (hj : j < 85) :
    Covers u (fun v => (s v).z j) (getJ a j) := by
  rw [getJ, dif_pos hj]
  exact (h ⟨j,hj⟩).1

theorem StateCovers.stage_ok {v : Space (dim m)} {t : Space (dim m) → State Nat ℝ}
    {x : StateJ (dim m)} (h : StateCovers v t x) (hv : InBox v w) (i : ℕ) :
    StateCovers v (fun y => stage (force table) (t y) (pair m y i)) (stageJ x (pairJ m w i)) := by
  intro j
  have hf := covers_mon (fun y => (t y).z) (getJ x) (kids table j.val)
    (fun k hk => h.get ((prefix_ok j.isLt).1 k hk))
  obtain ⟨ha,hb⟩ := covers_pair hv i
  have hw := (ha.mul (h j).2).add hf
  simp only [stageJ, vec_ofFn, stage]
  exact ⟨(h j).1.add (hb.mul hw), hw⟩

def stages (m : Method) (v : Space (dim m)) : List (ℝ × ℝ) :=
  (List.range (steps m)).map (pair m v)

def state (m : Method) (v : Space (dim m)) := run (force table) (stages m v)

theorem run_ok {v : Space (dim m)} (h : InBox v w) :
    StateCovers v (state m) (runJ m w) := by
  have go (l : List ℕ) (t : Space (dim m) → State Nat ℝ) (x : StateJ (dim m))
      (ht : StateCovers v t x) :
      StateCovers v (fun y => (l.map (pair m y)).foldl (stage (force table)) (t y))
        ((l.map (pairJ m w)).foldl stageJ x) := by
    induction l generalizing t x with
    | nil => exact ht
    | cons i l ih =>
      simp only [List.map_cons, List.foldl_cons]
      exact ih (fun y => stage (force table) (t y) (pair m y i)) (stageJ x (pairJ m w i))
        (StateCovers.stage_ok (m := m) ht h i)
  refine go (List.range (steps m)) (fun _ => zero)
    (Vector.replicate 85 (constJ _ 0, constJ _ 0)) ?_
  intro j
  simp only [vec_replicate, zero]
  exact ⟨covers_const holds_zero, covers_const holds_zero⟩

def error (m : Method) (j : ℕ) (v : Space (dim m)) := (state m v).z j + -exactR j
def G (m : Method) (v : Space (dim m)) : Space (dim m) := fun i => error m (row m i) v

theorem error_ok {v : Space (dim m)} (h : InBox v w) {j : ℕ} (hj : j < 85) :
    Covers v (error m j) (errorJ (runJ m w) j) := by
  have ht : Holds (rat (-1) (denom j)) (-exactR j) := by
    simpa [exactR, exactQ, denom, neg_div] using holds_rat (-1) _ (prefix_ok hj).2
  exact ((run_ok h).get hj).add (covers_const ht)

theorem row_lt (m : Method) (i : Fin (dim m)) : row m i < 85 := by
  unfold row
  cases h : (keep (ntrees m)).toArray[i.val]? with
  | none => exact Nat.zero_lt_succ _
  | some j =>
    have hj : j ∈ keep (ntrees m) := List.mem_toArray.mp (Array.mem_iff_getElem?.mpr ⟨_,h⟩)
    have hn : j < ntrees m := of_decide_eq_true (List.mem_filter.mp hj).2
    exact hn.trans (by unfold ntrees; split <;> decide)

theorem G_ok {v : Space (dim m)} (h : InBox v w) (i : Fin (dim m)) :
    Covers v (fun y => G m y i) (errors m (runJ m w))[i] := by
  simp only [errors, vec_ofFn]
  exact error_ok h (row_lt m i)

theorem checks (hm : m ∈ tables) :
    m.xs.size = 2 * steps m - 1 ∧ (m.order = 5 ∨ m.order = 6) ∧
    (ntrees m, dim m) ∈ counts ∧
    (∀ i : Fin (dim m), direction m m.active[i] = some i ∧ m.active[i] < m.xs.size) ∧
    0 < (errorJ (runJ m radius) (chain m)).val.lo ∧
    (∀ i, mag (move m (errors m (runJ m 0)) i) ≤ 10^36) ∧
    (∀ i, rowMag m (errors m (runJ m radius)) i ≤ 10^93) := by
  have hc := List.all_eq_true.mp boxes_valid m hm
  simpa only [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, true_implies, and_assoc] using hc

theorem satisfies_iff (hm : m ∈ tables) (v : Space (dim m)) :
    G m v = 0 ↔ ∀ j < ntrees m, (state m v).z j = exactR j := by
  obtain ⟨_, _, hc, _⟩ := checks hm
  obtain ⟨hl, _, he⟩ := order_reduction hc (stages m v)
  unfold state
  rw [← he]
  have hs : (keep (ntrees m)).toArray.size = dim m := by rw [List.size_toArray, hl]
  constructor
  · intro h j hj
    obtain ⟨i, hi, hij⟩ := Array.mem_iff_getElem.mp
      (show j ∈ (keep (ntrees m)).toArray by simpa using hj)
    have heq := congrFun h ⟨i, hi.trans_eq hs⟩
    simp only [G, error, row, Array.getElem?_eq_getElem hi, Option.getD_some, hij,
      Pi.zero_apply, ← sub_eq_add_neg, sub_eq_zero] at heq
    exact heq
  · intro h
    funext i
    have hi : i.val < (keep (ntrees m)).toArray.size := i.isLt.trans_eq hs.symm
    have hj : row m i ∈ keep (ntrees m) := by
      rw [row, Array.getElem?_eq_getElem hi, Option.getD_some]
      exact List.mem_toArray.mp (Array.getElem_mem hi)
    change (run (force table) (stages m v)).z (row m i) + -exactR (row m i) = 0
    rw [h _ hj, add_neg_cancel]

theorem chain_fails (hm : m ∈ tables) {v : Space (dim m)} (h : InBox v radius) :
    (state m v).z (chain m) ≠ exactR (chain m) := by
  have hc := (checks hm).2.2.2.2.1
  have e := (error_ok h (j := chain m) (by unfold chain; split <;> decide)).1.1
  intro he
  have hp : (0 : ℝ) < (errorJ (runJ m radius) (chain m)).val.lo := by exact_mod_cast hc
  simp only [error, he, add_neg_cancel, zero_mul] at e
  exact (not_lt_of_ge e) hp

#print axioms G_ok
#print axioms satisfies_iff
#print axioms chain_fails

end
end Boxes.Validated
