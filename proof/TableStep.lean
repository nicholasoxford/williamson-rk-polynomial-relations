import TableFlow

/-!
Exact correspondence of the Williamson recurrence with the table coordinates.
The argument intertwines the full two-register update, so it also applies to
any stage prefix, including the empty prefix, at every real step size.
-/
namespace Williamson.Certificate.Necessity
open Enumeration
noncomputable section
set_option maxHeartbeats 1200000

variable {n : ℕ}

/-- One Williamson step from the initial vector y. -/
def advance (cs : List (ℝ × ℝ)) (F : (Fin n → ℝ) → Fin n → ℝ)
    (y : Fin n → ℝ) (h : ℝ) : Fin n → ℝ :=
  (cs.foldl (stage (fun x i => h * F x i)) ⟨y, 0⟩).z

def scaleState (n : ℕ) (h : ℝ) (s : State ℕ ℝ) : State (Fin n) ℝ :=
  ⟨scale n h s.z, scale n h s.v⟩

theorem scale_zero (n : ℕ) (h : ℝ) : scaleState n h zero = zero := by
  simp [scaleState, zero]
  funext i
  simp [scale]

theorem scaled_force (hn : n ≤ 3047) (h : ℝ) (z : ℕ → ℝ) (i : Fin n) :
    h * field n (scale n h z) i = h ^ wt i.val * force table z i.val := by
  rw [field_scale hn, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel
    (show 1 ≤ wt i.val from weight_pos (i.isLt.trans_le hn))]

theorem scale_stage (hn : n ≤ 3047) (h : ℝ) (s : State ℕ ℝ) (ab : ℝ × ℝ) :
    stage (fun y i => h * field n y i) (scaleState n h s) ab =
      scaleState n h (stage (force table) s ab) := by
  unfold scaleState stage
  apply congrArg₂ State.mk
  all_goals
    funext i
    dsimp only
    rw [scaled_force hn]
    unfold scale
    ring

theorem scale_fold (hn : n ≤ 3047) (h : ℝ) (s : State ℕ ℝ) (cs : List (ℝ × ℝ)) :
    cs.foldl (stage (fun y i => h * field n y i)) (scaleState n h s) =
      scaleState n h (cs.foldl (stage (force table)) s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons ab cs ih => rw [List.foldl_cons, List.foldl_cons, scale_stage hn, ih]

theorem scale_run (hn : n ≤ 3047) (h : ℝ) (cs : List (ℝ × ℝ)) :
    run (fun y i => h * field n y i) cs = scaleState n h (run (force table) cs) := by
  unfold run
  rw [← scale_zero n h, scale_fold hn]

theorem output (hn : n ≤ 3047) (cs : List (ℝ × ℝ)) (h : ℝ) (i : Fin n) :
    advance cs (field n) 0 h i = h ^ wt i.val * (run (force table) cs).z i.val := by
  change (run (fun y i => h * field n y i) cs).z i = _
  rw [scale_run hn]
  rfl

theorem error (hn : n ≤ 3047) (cs : List (ℝ × ℝ)) (h : ℝ) (i : Fin n) :
    advance cs (field n) 0 h i - path n h i =
      h ^ wt i.val * ((run (force table) cs).z i.val - exactR i.val) := by
  rw [output hn, mul_sub]
  rfl

theorem all_steps_iff (hn : n ≤ 3047) (cs : List (ℝ × ℝ)) :
    (∀ h : ℝ, advance cs (field n) 0 h = path n h) ↔
      (∀ j < n, (run (force table) cs).z j = exactR j) := by
  constructor
  · intro he j hj
    have e := error hn cs 1 ⟨j,hj⟩
    rw [he, sub_self, one_pow, one_mul] at e
    exact sub_eq_zero.mp e.symm
  · intro ht h
    funext i
    rw [output hn, ht i.val i.isLt]
    rfl

#print axioms scale_run
#print axioms all_steps_iff
end
end Williamson.Certificate.Necessity
