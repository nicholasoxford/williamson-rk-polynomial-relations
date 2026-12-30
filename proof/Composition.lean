import Shear
import Enumeration
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
Symmetric composition on the two copies of the rooted-tree test equation.
Both arguments of a step retain their orientation after a Strang factor.
-/
namespace Williamson.Composition
open Certificate.Enumeration
noncomputable section

abbrev W := Tree → ℝ
abbrev Pair := W × W

def exactAt (s : ℝ) (t : Tree) : ℝ := s ^ vertices t / (factorial t : ℝ)
def diag (s : ℝ) : Pair := (exactAt s, exactAt s)

theorem diag_zero : diag 0 = (fun _ => 0, fun _ => 0) := by
  have hz : exactAt 0 = (fun _ => 0) := by
    funext t
    have hv : vertices t ≠ 0 := by cases t; rw [vertices]; omega
    simp only [exactAt, zero_pow hv, zero_div]
  rw [diag, hz]

def kick (h : ℝ) (q : Pair) : Pair :=
  (fun i => q.1 i + h * treeForce q.2 i, q.2)

def drift (h : ℝ) (q : Pair) : Pair :=
  (q.1, fun i => q.2 i + h * treeForce q.1 i)

def strang (h : ℝ) (q : Pair) : Pair :=
  kick (h/2) (drift h (kick (h/2) q))

def walk (ds : List ℝ) (h : ℝ) (q : Pair) : Pair :=
  ds.foldl (fun z a => strang (h*a) z) q

def coord (b : Bool) (q : Pair) (t : Tree) : ℝ := if b then q.1 t else q.2 t

def Exact (ds : List ℝ) (p : ℕ) : Prop :=
  ∀ (s h : ℝ) (b : Bool) (t : Tree), vertices t ≤ p →
    coord b (walk ds h (diag s)) t = exactAt (s+h) t

def defect (ds : List ℝ) (b : Bool) (t : Tree) : ℝ :=
  coord b (walk ds 1 (diag 0)) t - exactAt 1 t

def triple (ds : List ℝ) (a b : ℝ) :=
  ds.map (a * ·) ++ ds.map (b * ·) ++ ds.map (a * ·)

end
end Williamson.Composition
