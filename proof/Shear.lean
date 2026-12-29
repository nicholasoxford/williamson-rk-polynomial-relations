import Williamson
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
An alternating update keeps the previous and latest values. A Williamson
increment stores their difference divided by the most recent shear length.
The force can include a time step and need not be smooth.
-/
namespace Williamson.Shear
noncomputable section

variable {T : Type}

def Nonzero (ds : List ℝ) : Prop := ∀ d ∈ ds, d ≠ 0

def coefficientsFrom (prev : ℝ) : List ℝ → List (ℝ × ℝ)
  | [] => []
  | d :: ds => (-prev / d, d) :: coefficientsFrom d ds

def coefficients (ds : List ℝ) := coefficientsFrom 0 ds

def halveLast : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [ab] => [(ab.1, ab.2 / 2)]
  | ab :: cd :: cs => ab :: halveLast (cd :: cs)

def averaged (ds : List ℝ) := halveLast (coefficients ds)

theorem length_from (ds : List ℝ) (prev : ℝ) :
    (coefficientsFrom prev ds).length = ds.length := by
  induction ds generalizing prev with
  | nil => rfl
  | cons d ds ih => simp only [coefficientsFrom, List.length_cons, ih]

theorem length_coefficients (ds : List ℝ) : (coefficients ds).length = ds.length :=
  length_from ds 0

theorem length_halveLast (cs : List (ℝ × ℝ)) : (halveLast cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons ab cs ih =>
    cases cs with
    | nil => rfl
    | cons cd cs => exact congrArg Nat.succ ih

theorem length_averaged (ds : List ℝ) : (averaged ds).length = ds.length :=
  (length_halveLast _).trans (length_coefficients ds)

def move (F : (T → ℝ) → T → ℝ) (q : (T → ℝ) × (T → ℝ)) (d : ℝ) :
    (T → ℝ) × (T → ℝ) :=
  (q.2, fun i => q.1 i + d * F q.2 i)

def trajectory (F : (T → ℝ) → T → ℝ) (y : T → ℝ) (ds : List ℝ) :=
  ds.foldl (move F) (y, y)

def mean (q : (T → ℝ) × (T → ℝ)) : T → ℝ := fun i => (q.1 i + q.2 i) / 2

def output (F : (T → ℝ) → T → ℝ) (y : T → ℝ) (cs : List (ℝ × ℝ)) : T → ℝ :=
  (cs.foldl (stage F) ⟨y, fun _ => 0⟩).z

/-- Transfer for a tail of stages. For the averaged tail at least one stage
must remain, since a previously executed final update cannot be halved here. -/
theorem transfer (F : (T → ℝ) → T → ℝ) (ds : List ℝ) (hn : Nonzero ds)
    (u : T → ℝ) (s : State T ℝ) (prev : ℝ)
    (h : ∀ i, s.z i - prev * s.v i = u i) :
    ((coefficientsFrom prev ds).foldl (stage F) s).z =
        (ds.foldl (move F) (u, s.z)).2 ∧
    (ds ≠ [] → ((halveLast (coefficientsFrom prev ds)).foldl (stage F) s).z =
        mean (ds.foldl (move F) (u, s.z))) := by
  induction ds generalizing u s prev with
  | nil => exact ⟨rfl, fun hne => (hne rfl).elim⟩
  | cons d ds ih =>
    have hd := hn d (List.mem_cons_self ..)
    have ht : Nonzero ds := fun t ht => hn t (List.mem_cons_of_mem _ ht)
    let next := stage F s (-prev / d, d)
    have he : move F (u, s.z) d = (s.z, next.z) := by
      refine Prod.ext rfl ?_
      funext i
      change u i + d * F s.z i = s.z i + d * (-prev / d * s.v i + F s.z i)
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd, ← add_assoc,
        neg_mul, ← sub_eq_add_neg, h i]
    have hv : ∀ i, next.z i - d * next.v i = s.z i :=
      fun i => add_sub_cancel_right _ _
    have hs := ih ht s.z next d hv
    constructor
    · change _ = (ds.foldl (move F) (move F (u, s.z) d)).2
      rw [he]
      exact hs.1
    · intro _
      change _ = mean (ds.foldl (move F) (move F (u, s.z) d))
      rw [he]
      cases ds with
      | nil =>
        funext i
        change s.z i + d / 2 * (-prev / d * s.v i + F s.z i) =
            (s.z i + (s.z i + d * (-prev / d * s.v i + F s.z i))) / 2
        ring
      | cons e es => exact hs.2 (List.cons_ne_nil _ _)

/-- The most recently updated component is the Williamson output. -/
theorem direct_output (F : (T → ℝ) → T → ℝ) (y : T → ℝ)
    (ds : List ℝ) (hn : Nonzero ds) :
    output F y (coefficients ds) = (trajectory F y ds).2 :=
  (transfer F ds hn y ⟨y, fun _ => 0⟩ 0 (fun i => by simp)).1

/-- Halve the last B only to obtain the mean of the last two components. -/
theorem averaged_output (F : (T → ℝ) → T → ℝ) (y : T → ℝ)
    (ds : List ℝ) (hn : Nonzero ds) :
    output F y (averaged ds) = mean (trajectory F y ds) := by
  by_cases h : ds = []
  · subst ds
    funext i
    change y i = (y i + y i) / 2
    ring
  · exact (transfer F ds hn y ⟨y, fun _ => 0⟩ 0 (fun i => by simp)).2 h

#print axioms direct_output
#print axioms averaged_output
#print axioms length_coefficients
#print axioms length_averaged
end
end Williamson.Shear
