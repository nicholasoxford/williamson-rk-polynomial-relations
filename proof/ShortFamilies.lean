import ShortOrder

/-!
Identify the shear polynomials with the two affine families and printed
centers in Section 7. The coordinates u have sup norm at most one.
-/
namespace Williamson.Short
open Certificate.Sufficiency
open scoped ContDiff
set_option maxHeartbeats 1800000

def affine (c r : ℚ) (j : ℕ) : P := plus (constant c) (times (constant r) (variableP j))

def family13 {A : Type} (c : ℚ → A) (add mul : A → A → A)
    (a₁ a₂ a₃ b₁ b₂ : A) : List A :=
  let a₄ := add (c 1) (mul (c (-2)) (add (add a₁ a₂) a₃))
  let b₃ := add (c (1/2)) (mul (c (-1)) (add b₁ b₂))
  [a₁,b₁,a₂,b₂,a₃,b₃,a₄,b₃,a₃,b₂,a₂,b₁,a₁]

def family14 {A : Type} (q : ℚ → A) (add mul : A → A → A) (a b c : A) : List A :=
  let e := add (q 1) (mul (q (-2)) (add (add a b) c))
  let mid := fun x y => mul (q (1/2)) (add x y)
  [mul (q (1/2)) a,a,mid a b,b,mid b c,c,mid c e,e,mid e c,c,mid c b,b,mid b a,a]

def center13 : Fin 5 → ℚ :=
  ![34117711626608893/10^17, -11556397880852943/10^17, 91007844006896624/10^19,
    -19048598865349396/10^17, -43215518907354579/10^17]

def center14 : Fin 3 → ℚ :=
  ![78451361047755726382/10^20,23557321335935813369/10^20,-117767998417887100695/10^20]

def vars {d : ℕ} (c : Fin d → ℚ) (r : ℚ) := fun i : Fin d => affine (c i) r i.val

def expected13 :=
  let a := vars center13 (1/10^17)
  family13 constant plus times (a 0) (a 1) (a 2) (a 3) (a 4)

def expected14 :=
  let a := vars center14 (1/10^16)
  family14 constant plus times (a 0) (a 1) (a 2)

def equivalent : List P → List P → Bool
  | [], [] => true
  | p :: ps, q :: qs => same p q && equivalent ps qs
  | _,_ => false

theorem map_equiv {ps qs : List P} (h : equivalent ps qs = true) (x : ℕ → ℝ) :
    ps.map (value x) = qs.map (value x) := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp_all [equivalent]
  | cons p ps ih =>
    cases qs with
    | nil => simp [equivalent] at h
    | cons q qs =>
      simp only [equivalent,Bool.and_eq_true] at h
      rw [List.map_cons,List.map_cons,same_sound h.1 x,ih h.2]

theorem lengths13 : equivalent thirteen.ds expected13 = true := by native_decide
theorem lengths14 : equivalent fourteen.ds expected14 = true := by native_decide

noncomputable section
def atCenter {d : ℕ} (c : Fin d → ℚ) (r : ℚ) (u : Fin d → ℝ) (i : Fin d) :=
  (c i : ℝ) + (r : ℝ) * u i

theorem vars_eval {d : ℕ} (c : Fin d → ℚ) (r : ℚ) (u : Fin d → ℝ) (i : Fin d) :
    value (coord u) (vars c r i) = atCenter c r u i := by
  simp [vars, affine, value_plus, value_times, value_constant, value_variableP, coord, atCenter]

def realizes (avg : Bool) (ds : List ℝ) : Prop :=
  Shear.Nonzero ds ∧ OneStep ∞ 6 (scheme avg ds) ∧ ¬ OneStep ∞ 7 (scheme avg ds)

theorem averaged_family :
    ∃ u : Fin 5 → ℝ, ‖u‖ ≤ 1 ∧
      let a := atCenter center13 (1/10^17) u
      realizes true (family13 (fun t => (t : ℝ)) (· + ·) (· * ·)
        (a 0) (a 1) (a 2) (a 3) (a 4)) := by
  obtain ⟨u,hu,h⟩ := existence check13
  refine ⟨u,hu,?_⟩
  change realizes true (thirteen.ds.map (value (coord u))) at h
  rw [map_equiv lengths13] at h
  simpa only [expected13, family13, List.map_cons, List.map_nil, value_plus,
    value_times, value_constant, vars_eval] using h

theorem sevenfold_family :
    ∃ u : Fin 3 → ℝ, ‖u‖ ≤ 1 ∧
      let a := atCenter center14 (1/10^16) u
      realizes false (family14 (fun t => (t : ℝ)) (· + ·) (· * ·) (a 0) (a 1) (a 2)) := by
  obtain ⟨u,hu,h⟩ := existence check14
  refine ⟨u,hu,?_⟩
  change realizes false (fourteen.ds.map (value (coord u))) at h
  rw [map_equiv lengths14] at h
  simpa only [expected14, family14, List.map_cons, List.map_nil, value_plus,
    value_times, value_constant, vars_eval] using h

#print axioms averaged_family
#print axioms sevenfold_family
end
end Williamson.Short
