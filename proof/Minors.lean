import Std
/- Independently replay the modular witnesses using Lean's native backend.
   This executable checks arithmetic residues. It is not a kernel theorem
   relating the arrays below to the derivative of the real weight map. -/
namespace Minors
abbrev Vec := Array UInt32
abbrev Mat := Array Vec
def p : UInt64 := 1000003
@[inline] def modp (a : UInt64) : UInt32 := (a % p).toUInt32
def power (x : UInt64) (k : Nat) : UInt64 := Id.run do
  let mut a := x
  let mut r := 1
  let mut m := k
  for _ in [:24] do
    if m%2 == 1 then r := r*a%p
    a := a*a%p
    m := m/2
  return r
def det (input : Mat) : UInt64 := Id.run do
  let n := input.size
  let mut a := input
  let mut d : UInt64 := 1
  for j in [:n] do
    let mut k := j
    for i in [j:n] do
      if a[i]![j]! != 0 then
        k := i
        break
    if a[k]![j]! == 0 then return 0
    if k != j then
      d := p-d
      a := a.swapIfInBounds k j
    let pivot := a[j]!
    let f := pivot[j]!.toUInt64
    d := d*f%p
    let inv := power f 1000001
    for i in [j+1:n] do
      let (row,rest) := a.swapAt! i #[]
      a := rest
      let mut r := row
      let c := p - (r[j]!.toUInt64*inv%p)
      for u in [j+1:n] do
        r := r.set! u (modp (r[u]!.toUInt64 + c*pivot[u]!.toUInt64))
      a := a.set! i r
  return d

def readNats (s : String) := (s.trim.splitOn " ").map (fun x => x.toNat!)
def trees := (((include_str "data/children.txt").trim.splitOn "\n").map fun s => (readNats s).tail).toArray
def retained := readNats (include_str "data/keep.txt")

/-- Differentiate a product without division. The value is in slot zero. -/
def prodRow (z : Mat) (cs : List Nat) (l : Nat) : Vec := Id.run do
  if cs.isEmpty then return (Array.replicate l 0).set! 0 1
  let mut q := z[cs.head!]!
  for j in cs.tail do
    let x := z[j]!
    let x₀ := x[0]!.toUInt64
    let q₀ := q[0]!.toUInt64
    for k in [1:l] do
      q := q.set! k (modp (q₀*x[k]!.toUInt64 + x₀*q[k]!.toUInt64))
    q := q.set! 0 (modp (x₀*q₀))
  return q

def evaluate (n r : Nat) : UInt64 := Id.run do
  let s := (r+2)/2
  let mut z : Mat := Array.replicate n (Array.replicate (2*s) 0)
  let mut v := z
  let mut seed : UInt64 := 1
  for i in [:s] do
    seed := 16807*seed%2147483647
    let a := if i==0 then 0 else seed%29+1
    seed := 16807*seed%2147483647
    let b := seed%29+1
    let len := max 1 (2*i)
    for jj in [:n] do
      let j := n-1-jj
      let q := prodRow z trees[j]! len
      let (zj,zs) := z.swapAt! j #[]
      z := zs
      let (vj,vs) := v.swapAt! j #[]
      v := vs
      let mut x := zj
      let mut y := vj
      if i>0 then
        y := y.set! len y[0]!
        x := x.set! len (modp (b*y[0]!.toUInt64))
      for k in [:len] do
        let w := modp (q[k]!.toUInt64 + a*y[k]!.toUInt64)
        y := y.set! k w
        x := x.set! k (modp (x[k]!.toUInt64 + b*w.toUInt64))
      x := x.set! (2*i+1) y[0]!
      z := z.set! j x
      v := v.set! j y
  let a := ((retained.take r).map fun j => z[j]!.extract 1 (r+1)).toArray
  return det a

def expected : List (Nat × Nat × UInt64) :=
  [(1,1,1),(2,2,999834),(4,4,738747),(8,8,243541),(17,17,994029),
   (37,35,65026),(85,76,453425),(200,164,725057),(486,362,422355),
   (1205,803,843338),(3047,1808,363845)]
end Minors
def main : IO Unit := do
  for (n,r,t) in Minors.expected do
    let v := Minors.evaluate n r
    if v != t then throw (IO.userError s!"dimension {r} mismatch {v} vs {t}")
    IO.println s!"n={n} r={r} residue={v}"
    (← IO.getStdout).flush
