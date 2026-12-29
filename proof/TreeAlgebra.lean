import Enumeration
import RankAlgebra

/-! The coordinate algebra of the inductive tree type with no chosen
ordering of children. The retained weights are explicitly identified. -/
namespace Williamson.Rank
open Certificate Certificate.Enumeration
noncomputable section
set_option maxHeartbeats 1200000
variable {p n r : ℕ}

def treeWeight (t : Tree) (cs : AnyMethod) : ℝ :=
  (run treeForce cs.val).z t

def treeAlgebra (p : ℕ) : Subalgebra ℚ (AnyMethod → ℝ) :=
  Algebra.adjoin ℚ (Set.range fun t : {t : Tree // vertices t ≤ p} => treeWeight t.val)

theorem treeWeight_eq {t : Tree} (ht : vertices t ≤ 11) :
    treeWeight t = weight (code t) := by
  funext cs
  exact semantic cs.val t ht

theorem representative_eq {i : ℕ} (hi : i < 3047) :
    treeWeight (representative i) = weight i := by
  obtain ⟨_,he,hv,_⟩ := row hi
  have h : vertices (representative i) ≤ 11 := by
    rw [hv]
    exact ((bound (n := 3047) (p := 11) (r := 1808) (by decide)).2.2.2 i hi).mp hi
  rw [treeWeight_eq h, he]

theorem table_algebra_eq (hc : (p,n,r) ∈ cuts) :
    coordinateAlgebra n = treeAlgebra p := by
  obtain ⟨hp,hn,_,hb⟩ := bound hc
  unfold coordinateAlgebra treeAlgebra
  congr 1
  ext w
  constructor
  · rintro ⟨i,rfl⟩
    have hi := i.isLt.trans_le hn
    have ht := (row hi).2.2.1.le.trans ((hb i hi).mp i.isLt)
    exact ⟨⟨representative i.val,ht⟩,representative_eq hi⟩
  · rintro ⟨⟨t,ht⟩,rfl⟩
    obtain ⟨hi,hw,_⟩ := complete t (ht.trans hp)
    exact ⟨⟨code t,(hb _ hi).mpr (hw.le.trans ht)⟩,(treeWeight_eq (ht.trans hp)).symm⟩

def treePresentation (hc : (p,n,r) ∈ cuts) :
    MvPolynomial (Fin r) ℚ ≃ₐ[ℚ] treeAlgebra p :=
  (presentation (bound hc).2.2.1).trans (Subalgebra.equivOfEq _ _ (table_algebra_eq hc))

theorem treePresentation_X (hc : (p,n,r) ∈ cuts) (i : Fin r) :
    (treePresentation hc (MvPolynomial.X i)).val =
      treeWeight (representative ((keep n).toArray[i.val]?.getD 0)) := by
  obtain ⟨_,hn,h,_⟩ := bound hc
  have hi : i.val < (keep n).toArray.size := by
    rw [List.size_toArray, (order_reduction h []).1]
    exact i.isLt
  have hj : (keep n).toArray[i.val]?.getD 0 < n := by
    rw [Array.getElem?_eq_getElem hi, Option.getD_some]
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toArray.mp (Array.getElem_mem hi))).2
  rw [representative_eq (hj.trans_le hn)]
  exact presentation_X h i

def tree_algebra_eleven : MvPolynomial (Fin 1808) ℚ ≃ₐ[ℚ] treeAlgebra 11 :=
  treePresentation (n := 3047) (by decide)

#check tree_algebra_eleven
#print axioms treePresentation_X
#print axioms tree_algebra_eleven
end
end Williamson.Rank
