import OrderNecessity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finite.Prod

/-!
Finite sets of planar rooted trees of bounded size. Deleting the first
child of a non-leaf gives two smaller trees. This suffices for finiteness
without identifying permutations or using an enumeration table.
-/
namespace Williamson.Certificate.Planar
open Enumeration
noncomputable section

abbrev Small (p : ℕ) := {t : Tree // vertices t ≤ p}

private theorem finite_small (p : ℕ) : Set.Finite {t : Tree | vertices t ≤ p} := by
  induction p with
  | zero =>
    apply Set.finite_empty.subset
    intro t ht
    exact False.elim ((Necessity.Subtrees.pos t).not_ge ht)
  | succ p ih =>
    apply ((Set.finite_singleton (Tree.node [])).union (Set.Finite.image2 graft ih ih)).subset
    rintro ⟨ts⟩ ht
    change vertices (.node ts) ≤ p + 1 at ht
    cases ts with
    | nil => exact Or.inl rfl
    | cons u us =>
      rw [vertices, List.map_cons, List.sum_cons] at ht
      have hp := Necessity.Subtrees.pos u
      have hr : vertices (.node us) ≤ p := by rw [vertices]; omega
      have hu : vertices u ≤ p := by omega
      exact Or.inr ⟨.node us, hr, u, hu, rfl⟩

instance smallFintype (p : ℕ) : Fintype (Small p) := (finite_small p).fintype

def degree {p m : ℕ} (a : Fin m → Small p) : ℕ :=
  1 + ∑ k, vertices (a k).val

def parent {p m : ℕ} (a : Fin m → Small p) : Tree :=
  .node (List.ofFn fun k => (a k).val)

theorem degree_pos {p m : ℕ} (a : Fin m → Small p) : 0 < degree a := by
  unfold degree
  omega

private theorem product_eq (z : Tree → ℝ) (ts : List Tree) :
    childrenProduct z ts = (ts.map z).prod := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change childrenProduct z ts * z t = _
    rw [ih, List.map_cons, List.prod_cons, mul_comm]

theorem parent_data {p m : ℕ} (a : Fin m → Small p) (ha : degree a ≤ p) :
    vertices (parent a) ≤ p ∧ vertices (parent a) = degree a ∧
      (∀ k, vertices (a k).val < vertices (parent a)) ∧
      ∀ z : Tree → ℝ, treeForce z (parent a) = ∏ k, z (a k).val := by
  have he : vertices (parent a) = degree a := by
    rw [parent, vertices, List.map_ofFn, List.sum_ofFn]
    rfl
  refine ⟨he.le.trans ha, he, ?_, ?_⟩
  · intro k
    have hk : vertices (a k).val ≤ ∑ j, vertices (a j).val :=
      Finset.single_le_sum (f := fun j => vertices (a j).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [he, degree]
    omega
  · intro z
    rw [parent, treeForce, product_eq, List.map_ofFn, List.prod_ofFn]
    rfl

#print axioms smallFintype
#print axioms parent_data
end
end Williamson.Certificate.Planar
