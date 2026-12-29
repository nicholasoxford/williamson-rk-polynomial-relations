import Boxes
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
namespace Boxes
set_option maxHeartbeats 1000000

def Holds (x : I) (a : ℝ) := (x.lo:ℝ) ≤ a*scale ∧ a*scale ≤ x.hi
theorem spos : (0:ℤ) < scale := by unfold scale; positivity
attribute [local irreducible] scale
theorem positive : (0:ℝ) < scale := by exact_mod_cast spos

theorem holds_point (x : ℤ) : Holds (pt x) ((x:ℝ)/scale) := by
  simp [Holds,pt,div_mul_cancel₀ _ positive.ne']

theorem holds_neg {x : I} {a : ℝ} (hx : Holds x a) : Holds (-x) (-a) := by
  change (↑(-x.hi):ℝ) ≤ -a*scale ∧ -a*scale ≤ ↑(-x.lo)
  simpa [neg_mul] using And.intro hx.2 hx.1

theorem holds_add {x y : I} {a b : ℝ} (hx : Holds x a) (hy : Holds y b) :
    Holds (x+y) (a+b) := by
  change (↑(x.lo+y.lo):ℝ) ≤ (a+b)*scale ∧ (a+b)*scale ≤ ↑(x.hi+y.hi)
  simp only [Int.cast_add,add_mul]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem holds_out {l u d : ℤ} {a : ℝ} (hd : 0 < d)
    (h : (l:ℝ) ≤ a*scale*d ∧ a*scale*d ≤ u) : Holds (divOut l u d) a := by
  have bound (k : ℤ) : (↑(k/d):ℝ)*d ≤ k := by exact_mod_cast Int.ediv_mul_le k hd.ne'
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · exact le_of_mul_le_mul_right ((bound l).trans h.1) hp
  · apply le_of_mul_le_mul_right _ hp
    change a*scale*d ≤ (↑(-(-u/d)):ℝ)*d
    rw [Int.cast_neg,neg_mul]
    have h' := bound (-u)
    rw [Int.cast_neg] at h'
    exact h.2.trans (neg_le_neg_iff.mp (by simpa using h'))

theorem holds_rat (a b : ℤ) (hb : 0 < b) : Holds (rat a b) ((a:ℝ)/b) := by
  apply holds_out hb
  rw [mul_right_comm,div_mul_cancel₀ _ (by exact_mod_cast hb.ne'),Int.cast_mul]
  exact ⟨le_rfl,le_rfl⟩

private theorem betweenMul {l a u b : ℝ} (h : l ≤ a ∧ a ≤ u) :
    min (l*b) (u*b) ≤ a*b ∧ a*b ≤ max (l*b) (u*b) := by
  rcases le_total 0 b with hb|hb
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h.1 hb),
           le_max_of_le_right (mul_le_mul_of_nonneg_right h.2 hb)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h.2 hb),
           le_max_of_le_left (mul_le_mul_of_nonpos_right h.1 hb)⟩

theorem holds_mul {x y : I} {a b : ℝ} (hx : Holds x a) (hy : Holds y b) :
    Holds (x*y) (a*b) := by
  change Holds (times x y) _
  unfold times
  apply holds_out spos
  simp only [Int.cast_min,Int.cast_max,Int.cast_mul]
  rw [show a*b*(scale:ℝ)*scale = (a*scale)*(b*scale) by ring]
  have hl := betweenMul (b := (y.lo:ℝ)) hx
  have hu := betweenMul (b := (y.hi:ℝ)) hx
  have hv := betweenMul (b := a*scale) hy
  rw [mul_comm _ (a*scale),mul_comm (y.hi:ℝ) _,mul_comm (b*scale) _] at hv
  exact ⟨(min_le_min hl.1 hu.1).trans hv.1,hv.2.trans (max_le_max hl.2 hu.2)⟩

theorem holds_mag {x : I} {a : ℝ} (hx : Holds x a) :
    |a| *scale ≤ (mag x:ℝ) := by
  rw [← abs_of_pos positive,← abs_mul,mag,Int.cast_max,Int.cast_neg,abs_le]
  exact ⟨(neg_le.mpr (le_max_left _ _)).trans hx.1,hx.2.trans (le_max_right _ _)⟩

/-- One directional component of an interval jet. -/
def Encloses (x dx : I) (f : ℝ → ℝ) (t : ℝ) :=
  Holds x (f t) ∧ ∃ d, HasDerivAt f d t ∧ Holds dx d

variable {x dx y dy : I} {f g : ℝ → ℝ} {t : ℝ}
theorem jet_mul (hf : Encloses x dx f t) (hg : Encloses y dy g t) :
    Encloses (x*y) (x*dy + dx*y) (fun u => f u * g u) t := by
  obtain ⟨a,d,df,hd⟩ := hf
  obtain ⟨b,e,dg,he⟩ := hg
  refine ⟨holds_mul a b,_,df.fun_mul dg,?_⟩
  rw [add_comm]
  exact holds_add (holds_mul a he) (holds_mul hd b)

theorem jet_add (hf : Encloses x dx f t) (hg : Encloses y dy g t) :
    Encloses (x+y) (dx+dy) (fun u => f u + g u) t := by
  obtain ⟨a,d,df,hd⟩ := hf
  obtain ⟨b,e,dg,he⟩ := hg
  exact ⟨holds_add a b,_,df.fun_add dg,holds_add hd he⟩

#print axioms holds_mul
#print axioms jet_mul
end Boxes
