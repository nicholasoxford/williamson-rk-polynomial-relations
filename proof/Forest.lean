import Williamson
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! Soundness of individual identities. Data choose indices, never propositions.
    The children table is shared by the forcing function and all checks. -/
namespace Williamson.Certificate
abbrev Table := Array (List Nat)
abbrev Row := List (Int × List Nat)
def kids (t : Table) (i : Nat) := t[i]?.getD []
def mon {K : Type} [CommRing K] (z : Nat → K) (m : List Nat) := (m.map z).prod
def force (t : Table) (z : Nat → ℝ) (i : Nat) := mon z (kids t i)
def ev {K : Type} [CommRing K] (z : Nat → K) : Row → K
  | [] => 0
  | (a,m)::r => a * mon z m + ev z r

def sorted (l : List Nat) := l.mergeSort (· ≤ ·)
theorem sort_eq {l r : List Nat} (h : l = sorted r) (x : Nat → ℝ) :
    mon x l = mon x r :=
  ((h ▸ List.mergeSort_perm r (fun i j => decide (i ≤ j)) : l.Perm r).map x).prod_eq

def attached (t : Table) (i j k : Nat) : Bool :=
  kids t k == sorted (j :: kids t i)
theorem attach_eq {t : Table} {i j k} (h : attached t i j k) (z : Nat → ℝ) :
    force t z k = force t z i * z j := by
  unfold attached at h
  unfold force
  rw [sort_eq (of_decide_eq_true (by simpa using h) : kids t k = sorted (j :: kids t i))]
  simp [mon, mul_comm]

def okTriple (t : Table) (p : Pattern Nat) :=
  attached t p.b p.c p.u1 && attached t p.c p.b p.u2 &&
  attached t p.c p.a p.u3 && attached t p.a p.c p.u4 &&
  attached t p.a p.b p.u5 && attached t p.b p.a p.u6 &&
  attached t p.a p.u1 p.w1 && attached t p.a p.u2 p.w2 &&
  attached t p.b p.u3 p.w3 && attached t p.b p.u4 p.w4 &&
  attached t p.c p.u5 p.w5 && attached t p.c p.u6 p.w6

theorem fit {t : Table} {p : Pattern Nat} (h : okTriple t p) : p.Fits (force t) := by
  intro z
  simp only [okTriple, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩,k⟩,l⟩,m⟩ := h
  simp only [Pattern.X, Pattern.Y, Pattern.Z, Pattern.D, attach_eq a z, attach_eq b z,
    attach_eq c z, attach_eq d z, attach_eq e z, attach_eq f z, attach_eq g z,
    attach_eq i z, attach_eq j z, attach_eq k z, attach_eq l z, attach_eq m z]
  refine ⟨trivial, trivial, trivial, ?_⟩
  ring

def base (p : Pattern Nat) : Row :=
  [(1,[p.a,p.u1]),(-1,[p.a,p.u2]),(1,[p.b,p.u3]),(-1,[p.b,p.u4]),
   (1,[p.c,p.u5]),(-1,[p.c,p.u6]),(-1,[p.w1]),(1,[p.w2]),
   (-1,[p.w3]),(1,[p.w4]),(-1,[p.w5]),(1,[p.w6])]

def holds (t : Table) (r : Row) := ∀ cs, ev (run (force t) cs).z r = 0

theorem valid_base {t : Table} {p : Pattern Nat} (h : okTriple t p) : holds t (base p) := by
  intro cs
  rw [← p.identity (fit h) cs]
  simp [base,ev,mon,Pattern.H,Pattern.X,Pattern.Y,Pattern.Z,Pattern.D]
  ring

/-- A lifted row is represented by pairs of signed coefficients and single indices. -/
abbrev Links := List (Int × Nat)
def linear (l : Links) : Row := l.map fun a => (a.1,[a.2])
def linkOK (t : Table) (m : List Nat) : Row → Links → Bool
  | [], [] => true
  | (c,u)::r, (d,i)::l => c == d && kids t i == sorted (m ++ u) && linkOK t m r l
  | _, _ => false

theorem linked {t : Table} {m : List Nat} {r : Row} {l : Links} (h : linkOK t m r l)
    (z : Nat → ℝ) : ev (force t z) (linear l) = mon z m * ev z r := by
  induction r generalizing l with
  | nil => cases l <;> simp_all [linkOK,linear,ev]
  | cons a r ih =>
    obtain ⟨c,u⟩ := a
    cases l with
    | nil => simp [linkOK] at h
    | cons a l =>
      obtain ⟨d,i⟩ := a
      simp only [linkOK,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨rfl,hi⟩,hr⟩ := h
      have hx : force t z i = mon z m * mon z u := by
        unfold force
        rw [sort_eq hi]
        simp [mon]
      change ev (force t z) ((_,[i])::linear l) = _
      rw [ev,ev,ih hr]
      have hm : mon (force t z) [i] = force t z i := by simp [mon]
      rw [hm,hx]
      ring

theorem islin (l : Links) (x y : Nat → ℝ) (b : ℝ) :
    ev (fun i => x i + b*y i) (linear l) = ev x (linear l) + b * ev y (linear l) := by
  induction l with
  | nil => simp [linear,ev]
  | cons a l ih =>
    obtain ⟨d,i⟩ := a
    change ev _ ((d,[i])::linear l) = ev _ ((d,[i])::linear l) + b * ev _ ((d,[i])::linear l)
    rw [ev,ev,ev,ih]
    simp [mon]
    ring

theorem valid_lift {t : Table} {m : List Nat} {r : Row} {l : Links}
    (h : linkOK t m r l) (hr : holds t r) : holds t (linear l) := by
  intro cs
  have hz : ev (fun _ => (0:ℝ)) (linear l) = 0 := by
    have e := islin l (fun _ => 0) (fun _ => 0) 1
    simp at e
    exact e
  exact (lift_zero (F:=force t) (fun z => ev z (linear l)) hz (islin l)
    (fun z => ev z r) (fun z => mon z m) (linked h) hr cs).1

end Williamson.Certificate
