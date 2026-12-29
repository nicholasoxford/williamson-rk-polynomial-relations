import ShortBase

/-!
Input format for the two short examples. Each line represents a sum of
monomials, separated by semicolons. A term consists of numerator, denominator
and the list of variable indices. The checks use the decoded values directly.
-/
namespace Williamson.Short
set_option maxHeartbeats 2000000

structure Witness (d : ℕ) where
  ds : List P
  T : Fin d → P
  Q : ℕ → Fin d → P

def readTerm (s : String) : List ℕ × ℚ :=
  match (s.splitOn " ").map (fun t => t.toInt?.getD 0) with
  | a :: b :: js => (js.map Int.toNat, (a : ℚ) / b)
  | _ => ([],0)

def readWitness (d s : ℕ) (data : String) : Witness d :=
  let ps := ((data.trim.splitOn "\n").map fun line =>
    (line.splitOn ";").map readTerm).toArray
  ⟨ps.toList.take s,
    fun i => ps[s + i.val]?.getD [],
    fun j i => ps[s + d + j*d + i.val]?.getD []⟩

def thirteen := readWitness 5 13 (include_str "data/short13.txt")
def fourteen := readWitness 3 14 (include_str "data/short14.txt")

theorem size13 : thirteen.ds.length = 13 := by native_decide
theorem size14 : fourteen.ds.length = 14 := by native_decide

end Williamson.Short
