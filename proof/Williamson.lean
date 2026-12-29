import Std

/-!
Polynomial identities for the Williamson recurrence.
The list of stages is in time order. Only Lean's standard library is used.
-/
namespace Williamson
open Lean.Grind
variable {R T : Type} [CommRing R]
set_option maxHeartbeats 2000000

structure State (T R : Type) where
  z : T → R
  v : T → R

def zero : State T R := ⟨fun _ => 0, fun _ => 0⟩

def stage (F : (T → R) → T → R) (s : State T R) (ab : R × R) : State T R :=
  let w := fun i => ab.1 * s.v i + F s.z i
  ⟨fun i => s.z i + ab.2 * w i, w⟩

def run (F : (T → R) → T → R) (cs : List (R × R)) :=
  cs.foldl (stage F) zero

/-- A triple a,b,c, the six single grafts u, and the six double grafts w.
    In cyclic order the signs within each pair are +,-. -/
structure Pattern (T : Type) where
  a : T
  b : T
  c : T
  u1 : T
  u2 : T
  u3 : T
  u4 : T
  u5 : T
  u6 : T
  w1 : T
  w2 : T
  w3 : T
  w4 : T
  w5 : T
  w6 : T

namespace Pattern
variable (t : Pattern T)

def X (z : T → R) := z t.u1 - z t.u2
def Y (z : T → R) := z t.u3 - z t.u4
def Z (z : T → R) := z t.u5 - z t.u6
def D (z : T → R) := (z t.w1 - z t.w2) + (z t.w3 - z t.w4) + (z t.w5 - z t.w6)

def Fits (F : (T → R) → T → R) : Prop := ∀ z,
  t.X (F z) = F z t.b * z t.c - F z t.c * z t.b ∧
  t.Y (F z) = F z t.c * z t.a - F z t.a * z t.c ∧
  t.Z (F z) = F z t.a * z t.b - F z t.b * z t.a ∧
  t.D (F z) = F z t.a * t.X z + F z t.b * t.Y z + F z t.c * t.Z z

def H (z : T → R) := z t.a * t.X z + z t.b * t.Y z + z t.c * t.Z z - t.D z

def Inv (s : State T R) : Prop :=
  t.X s.v = s.v t.b * s.z t.c - s.v t.c * s.z t.b ∧
  t.Y s.v = s.v t.c * s.z t.a - s.v t.a * s.z t.c ∧
  t.Z s.v = s.v t.a * s.z t.b - s.v t.b * s.z t.a ∧
  t.D s.v = s.v t.a * t.X s.z + s.v t.b * t.Y s.z + s.v t.c * t.Z s.z ∧
  t.H s.z = 0

theorem linX (x y : T → R) (b : R) :
    t.X (fun i => x i + b * y i) = t.X x + b * t.X y := by
  unfold X
  grind

theorem linY (x y : T → R) (b : R) :
    t.Y (fun i => x i + b * y i) = t.Y x + b * t.Y y := by
  unfold Y
  grind

theorem linZ (x y : T → R) (b : R) :
    t.Z (fun i => x i + b * y i) = t.Z x + b * t.Z y := by
  unfold Z
  grind

theorem linD (x y : T → R) (b : R) :
    t.D (fun i => x i + b * y i) = t.D x + b * t.D y := by
  unfold D
  grind

theorem kick {F : (T → R) → T → R} (hf : t.Fits F)
    (s : State T R) (h : t.Inv s) (a : R) :
    t.Inv (⟨s.z, fun i => a * s.v i + F s.z i⟩ : State T R) := by
  have he := hf s.z
  have add (x y : R) : x + y = y + x := by grind
  have eq : (fun i => a * s.v i + F s.z i) = (fun i => F s.z i + a * s.v i) :=
    funext fun _ => add _ _
  rw [eq]
  obtain ⟨e1,e2,e3,e4⟩ := he
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  simp only [Inv, linX, linY, linZ, linD, e1,e2,e3,e4,h1,h2,h3,h4,h5]
  grind

theorem drift (s : State T R) (h : t.Inv s) (b : R) :
    t.Inv (⟨fun i => s.z i + b * s.v i, s.v⟩ : State T R) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have d : t.D s.z = s.z t.a * t.X s.z + s.z t.b * t.Y s.z + s.z t.c * t.Z s.z := by
    unfold H at h5
    grind
  simp only [Inv,H,linX,linY,linZ,linD,h1,h2,h3,h4,d]
  grind

theorem preserve {F : (T → R) → T → R} (hf : t.Fits F)
    (cs : List (R × R)) (s : State T R) (h : t.Inv s) :
    t.Inv (cs.foldl (stage F) s) := by
  induction cs generalizing s with
  | nil => exact h
  | cons ab cs ih => exact ih _ (t.drift _ (t.kick hf _ h ab.1) ab.2)

theorem identity {F : (T → R) → T → R} (hf : t.Fits F)
    (cs : List (R × R)) : t.H (run F cs).z = 0 := by
  have hz : t.Inv (zero : State T R) := by
    simp only [Inv, H, X, Y, Z, D, zero]
    grind
  exact (t.preserve hf cs _ hz).2.2.2.2
end Pattern

/-- Adjoin one child to a tree. F is the product of child coordinates. -/
def grafts (F : (T → R) → T → R) (g : T → T → T) :=
  ∀ (z : T → R) i j, F z (g i j) = F z i * z j

def triple (g : T → T → T) (a b c : T) : Pattern T :=
  ⟨a,b,c, g b c,g c b,g c a,g a c,g a b,g b a,
    g a (g b c),g a (g c b),g b (g c a),g b (g a c),g c (g a b),g c (g b a)⟩

theorem triple_identity {F : (T → R) → T → R} {g : T → T → T}
    (hg : grafts F g) (a b c : T) (cs : List (R × R)) :
    (triple g a b c).H (run F cs).z = 0 := by
  apply Pattern.identity
  intro z
  simp only [Pattern.X, Pattern.Y, Pattern.Z, Pattern.D, triple, hg z]
  grind

/-- Use a list to represent the children. The force is symmetric in them.
    No bound on depth, arity, or the length of the stage list is needed. -/
inductive Tree where
  | node : List Tree → Tree

def childrenProduct (z : Tree → R) (xs : List Tree) : R :=
  xs.foldr (fun j acc => acc * z j) 1

def treeForce (z : Tree → R) : Tree → R
  | .node xs => childrenProduct z xs

def graft : Tree → Tree → Tree
  | .node xs, j => .node (j :: xs)

theorem tree_identity (a b c : Tree) (cs : List (R × R)) :
    (triple graft a b c).H (run treeForce cs).z = 0 := by
  apply triple_identity
  intro z i j
  cases i
  rfl

/-- Zero forcing along every reachable prefix implies a zero output.
    Take L to be the linear combination of grafted coordinates I(mH). -/
theorem lift_zero {F : (T → R) → T → R} (L : (T → R) → R)
    (lz : L (fun _ => 0) = 0)
    (lin : ∀ (x y : T → R) b, L (fun i => x i + b * y i) = L x + b * L y)
    (H m : (T → R) → R)
    (force : ∀ z, L (F z) = m z * H z)
    (h : ∀ cs, H (run F cs).z = 0)
    (cs : List (R × R)) : L (run F cs).z = 0 ∧ L (run F cs).v = 0 := by
  suffices aux : ∀ tail pre : List (R × R),
      L (run F pre).z = 0 → L (run F pre).v = 0 →
      L (run F (pre ++ tail)).z = 0 ∧ L (run F (pre ++ tail)).v = 0 from
    aux cs [] lz lz
  intro tail
  induction tail with
  | nil => intro pre hz hv; simp [hz,hv]
  | cons ab tail ih =>
    intro pre hz hv
    rw [← List.singleton_append, ← List.append_assoc]
    apply ih (pre ++ [ab])
    all_goals
      have e : run F (pre ++ [ab]) = stage F (run F pre) ab := by
        simp [run, List.foldl_append]
      have eq : (fun i => ab.1 * (run F pre).v i + F (run F pre).z i) =
          (fun i => F (run F pre).z i + ab.1 * (run F pre).v i) := by
        funext i
        grind
      rw [e]
      simp only [stage,eq,lin,force,h pre,hz,hv]
      grind

namespace Six
/- The first 37 rooted trees, indexed from 0. Each factor is a child.
   Coordinates above 36 are unused. -/
def F (z : Nat → R) : Nat → R
  | 0 => 1
  | 1 => z 0
  | 2 => z 0 * z 0
  | 3 => z 1
  | 4 => z 0 * z 0 * z 0
  | 5 => z 0 * z 1
  | 6 => z 2
  | 7 => z 3
  | 8 => z 0 * z 0 * z 0 * z 0
  | 9 => z 0 * z 0 * z 1
  | 10 => z 0 * z 2
  | 11 => z 0 * z 3
  | 12 => z 1 * z 1
  | 13 => z 4
  | 14 => z 5
  | 15 => z 6
  | 16 => z 7
  | 17 => z 0 * z 0 * z 0 * z 0 * z 0
  | 18 => z 0 * z 0 * z 0 * z 1
  | 19 => z 0 * z 0 * z 2
  | 20 => z 0 * z 0 * z 3
  | 21 => z 0 * z 1 * z 1
  | 22 => z 0 * z 4
  | 23 => z 0 * z 5
  | 24 => z 0 * z 6
  | 25 => z 0 * z 7
  | 26 => z 1 * z 2
  | 27 => z 1 * z 3
  | 28 => z 8
  | 29 => z 9
  | 30 => z 10
  | 31 => z 11
  | 32 => z 12
  | 33 => z 13
  | 34 => z 14
  | 35 => z 15
  | 36 => z 16
  | _ => 0

def gamma : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 6
  | 4 => 4
  | 5 => 8
  | 6 => 12
  | 7 => 24
  | 8 => 5
  | 9 => 10
  | 10 => 15
  | 11 => 30
  | 12 => 20
  | 13 => 20
  | 14 => 40
  | 15 => 60
  | 16 => 120
  | 17 => 6
  | 18 => 12
  | 19 => 18
  | 20 => 36
  | 21 => 24
  | 22 => 24
  | 23 => 48
  | 24 => 72
  | 25 => 144
  | 26 => 36
  | 27 => 72
  | 28 => 30
  | 29 => 60
  | 30 => 90
  | 31 => 180
  | 32 => 120
  | 33 => 120
  | 34 => 240
  | 35 => 360
  | 36 => 720
  | _ => 1

def fork : Pattern Nat := ⟨0,1,2,10,9,4,6,3,2,30,29,22,24,20,19⟩
def chain : Pattern Nat := ⟨0,1,3,11,12,5,7,3,2,31,32,23,25,27,26⟩

theorem forkFits : fork.Fits (F (R:=R)) := by
  intro z
  simp only [Pattern.X,Pattern.Y,Pattern.Z,Pattern.D,fork,F]
  grind

theorem chainFits : chain.Fits (F (R:=R)) := by
  intro z
  simp only [Pattern.X,Pattern.Y,Pattern.Z,Pattern.D,chain,F]
  grind

def reduced (z t : Nat → R) : Prop := ∀ i, i < 37 → i ≠ 30 → i ≠ 32 → z i = t i
def full (z t : Nat → R) : Prop := ∀ i, i < 37 → z i = t i

theorem suffices35 (cs : List (R × R)) (t : Nat → R)
    (hf : fork.H t = 0) (hc : chain.H t = 0) :
    reduced (run F cs).z t ↔ full (run F cs).z t := by
  constructor
  · intro h i hi
    have eq1 := fork.identity forkFits cs
    have eq2 := chain.identity chainFits cs
    simp only [Pattern.H,Pattern.X,Pattern.Y,Pattern.Z,Pattern.D,fork,chain] at eq1 eq2 hf hc
    by_cases h30 : i = 30
    · subst i
      clear eq2 hc
      unfold reduced at h
      grind
    by_cases h32 : i = 32
    · subst i
      clear eq1 hf
      unfold reduced at h
      grind
    exact h i hi h30 h32
  · exact fun h i hi _ _ => h i hi

def target (i : Nat) : Rat := 1 / (gamma i : Rat)
theorem exactFork : fork.H target = 0 := by decide +kernel
theorem exactChain : chain.H target = 0 := by decide +kernel

theorem rational_order_six (cs : List (Rat × Rat)) :
    reduced (run F cs).z target ↔ full (run F cs).z target :=
  suffices35 cs target exactFork exactChain

/-- Transport the exact target through a rational scalar map.
    This includes the usual inclusion of rationals into the real field. -/
theorem order_six (cs : List (R × R)) (e : Rat → R)
    (ez : e 0 = 0) (ea : ∀ x y, e (x+y) = e x + e y)
    (es : ∀ x y, e (x-y) = e x - e y) (em : ∀ x y, e (x*y) = e x * e y) :
    reduced (run F cs).z (fun i => e (target i)) ↔
    full (run F cs).z (fun i => e (target i)) := by
  have transport (t : Pattern Nat) (ht : t.H target = 0) :
      t.H (fun i => e (target i)) = 0 := by
    have h := congrArg e ht
    simpa only [Pattern.H,Pattern.X,Pattern.Y,Pattern.Z,Pattern.D,ez,ea,es,em] using h
  exact suffices35 cs _ (transport fork exactFork) (transport chain exactChain)
end Six
end Williamson
#print axioms Williamson.tree_identity
#print axioms Williamson.lift_zero
#print axioms Williamson.Six.suffices35
#print axioms Williamson.Six.order_six
