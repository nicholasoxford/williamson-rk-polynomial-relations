import Composition

/-!
The endpoint condition used in repeated symmetric composition. A block
records both endpoints explicitly, so the extra condition for concatenation
is just nonvanishing at the join.
-/
namespace Williamson.Composition
noncomputable section

/-- A nonempty list with first entry x, last entry z, all entries nonzero
and all sums of adjacent entries nonzero. -/
inductive Block : List ℝ → ℝ → ℝ → Prop
  | single {x : ℝ} (hx : x ≠ 0) : Block [x] x x
  | cons {x y z : ℝ} {ds : List ℝ} (hx : x ≠ 0) (hxy : x + y ≠ 0)
      (hd : Block ds y z) : Block (x :: ds) x z

def Good (ds : List ℝ) : Prop := ∃ x, Block ds x x

theorem good_one : Good [1] := ⟨1, .single one_ne_zero⟩

theorem Block.first_ne {ds : List ℝ} {x z : ℝ} (hd : Block ds x z) : x ≠ 0 := by
  cases hd with
  | single hx => exact hx
  | cons hx _ _ => exact hx

theorem Block.scaled {ds : List ℝ} {x z : ℝ} (hd : Block ds x z)
    {a : ℝ} (ha : a ≠ 0) : Block (ds.map (a * ·)) (a * x) (a * z) := by
  induction hd with
  | single hx => exact .single (mul_ne_zero ha hx)
  | cons hx hxy _ ih =>
    exact .cons (mul_ne_zero ha hx) (by rw [← mul_add]; exact mul_ne_zero ha hxy) ih

theorem Block.append {ds es : List ℝ} {x y z w : ℝ} (hd : Block ds x y)
    (he : Block es z w) (h : y + z ≠ 0) : Block (ds ++ es) x w := by
  induction hd with
  | single hx => exact .cons hx h he
  | cons hx hxy _ ih => exact .cons hx hxy (ih h)

theorem good_triple {ds : List ℝ} (hd : Good ds) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) : Good (triple ds a b) := by
  obtain ⟨x,hx⟩ := hd
  have h : a * x + b * x ≠ 0 := by
    rw [← add_mul]
    exact mul_ne_zero hab hx.first_ne
  have h' : b * x + a * x ≠ 0 := by rw [add_comm]; exact h
  exact ⟨a * x, ((hx.scaled ha).append (hx.scaled hb) h).append (hx.scaled ha) h'⟩

/-- Emit a merged half shear and a full shear per Strang factor. The final
half shear is omitted because it leaves the second component unchanged. -/
def shears (prev : ℝ) : List ℝ → List ℝ
  | [] => []
  | d :: ds => (prev + d) / 2 :: d :: shears d ds

theorem shears_length (prev : ℝ) (ds : List ℝ) :
    (shears prev ds).length = 2 * ds.length := by
  induction ds generalizing prev with
  | nil => rfl
  | cons d ds ih =>
    rw [shears, List.length_cons, List.length_cons, ih, List.length_cons]
    omega

theorem Block.shears_nonzero {ds : List ℝ} {x z : ℝ} (hd : Block ds x z)
    {prev : ℝ} (h : prev + x ≠ 0) : Shear.Nonzero (shears prev ds) := by
  induction hd generalizing prev with
  | single hx =>
    have hv := div_ne_zero h (two_ne_zero : (2 : ℝ) ≠ 0)
    simp only [Shear.Nonzero, shears, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl)
    · exact hv
    · exact hx
  | cons hx hxy _ ih =>
    have hv := div_ne_zero h (two_ne_zero : (2 : ℝ) ≠ 0)
    rw [shears]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hv
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hx
    exact ih hxy t ht

private theorem merge_halves (r d : ℝ) (q : Pair) :
    kick ((r + d) / 2) q = kick (d/2) (kick (r/2) q) := by
  refine Prod.ext ?_ rfl
  funext i
  simp only [kick]
  ring

/-- Carry the pending last half shear of the preceding factor into the
next one. The two alternating moves restore the orientation of the pair. -/
theorem shears_walk (ds : List ℝ) (prev : ℝ) (q : Pair) :
    ((shears prev ds).foldl (Shear.move treeForce) q).2 =
      (walk ds 1 (kick (prev/2) q)).2 := by
  induction ds generalizing prev q with
  | nil => rfl
  | cons d ds ih =>
    change ((shears d ds).foldl (Shear.move treeForce)
      (drift d (kick ((prev+d)/2) q))).2 =
      (walk ds 1 (strang (1*d) (kick (prev/2) q))).2
    rw [ih, merge_halves, one_mul]
    rfl

/-- The ordered coefficients are explicit, including the first zero A. -/
def mergedCoefficients (ds : List ℝ) : List (ℝ × ℝ) :=
  Shear.coefficients (shears 0 ds)

theorem merged_data {ds : List ℝ} (hd : Good ds) :
    (mergedCoefficients ds).length = 2 * ds.length ∧
    ((mergedCoefficients ds).head?.getD (0,0)).1 = 0 ∧
    (run treeForce (mergedCoefficients ds)).z = (walk ds 1 (diag 0)).2 := by
  obtain ⟨x,hx⟩ := hd
  have hn : Shear.Nonzero (shears 0 ds) :=
    hx.shears_nonzero (by simpa only [zero_add] using hx.first_ne)
  unfold mergedCoefficients
  refine ⟨(Shear.length_coefficients _).trans (shears_length _ _), ?_, ?_⟩
  · cases shears 0 ds with
    | nil => rfl
    | cons d rest =>
      change -(0 : ℝ) / d = 0
      simp
  · refine (Shear.direct_output treeForce (fun _ => 0) _ hn).trans ?_
    have hz (q : Pair) : kick 0 q = q := by simp [kick]
    unfold Shear.trajectory
    rw [shears_walk, zero_div, hz, diag_zero]

theorem merged {ds : List ℝ} (hd : Good ds) :
    ∃ cs : List (ℝ × ℝ), cs.length = 2 * ds.length ∧
      (cs.head?.getD (0,0)).1 = 0 ∧ (run treeForce cs).z = (walk ds 1 (diag 0)).2 :=
  ⟨mergedCoefficients ds, merged_data hd⟩

#print axioms good_one
#print axioms good_triple
#print axioms shears_walk
#print axioms merged_data
#print axioms merged
end
end Williamson.Composition
