import RR1296Direct522SourceShape
namespace RR1296Direct522SparseBridge
open RR1296Direct522SourceShape D6Direct522Data D6DirectWeightedBasisCore D6InjectiveRing
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def denseRow (r:Nat) : List (Nat×Six Int) :=
  (List.range 42).map (fun j => (j,sourceRow r j))
def sparseRow (r:Nat) : List (Nat×Six Int) :=
  (denseRow r).filter (fun z => !decide (z.2 = (zero6:Six Int)))

theorem mul6_zero_left {R:Type}[Lean.Grind.CommRing R] (x:Six R) :
    mul6 (zero6:Six R) x=zero6 := by
  cases x with
  | mk lo hi =>
    cases lo; cases hi
    unfold mul6 mul3 sub3 add3 zero6 zero3
    dsimp
    congr 1 <;> congr 1 <;> grind

theorem row_zero_filter (row:List (Nat×Six Int)) (W:Nat→Int) (T:Nat→Six Int) :
    rowDotRec (row.filter (fun z => !decide (z.2 = (zero6:Six Int)))) W T =
      rowDotRec row W T := by
  induction row with
  | nil => rfl
  | cons z zs ih =>
    by_cases hz:z.2=zero6
    · simp [List.filter, hz, rowDotRec, ih, mul6_zero_left, add6_zero_left]
    · simp [List.filter, hz, rowDotRec, ih]

theorem dense_from_sparse (r k:Nat)
    (h:sparseRow r=(rows[r]?.getD [])) (hr:r<18) (hk:k<24) :
    rowDotRec (denseRow r) weightAt (fun j=>colAt j k)=zero6 := by
  rw [←row_zero_filter (denseRow r) weightAt (fun j=>colAt j k)]
  change rowDotRec (sparseRow r) weightAt (fun j=>colAt j k)=zero6
  rw [h]
  exact D6Direct522Checks.direct522_all r k hr hk

#print axioms mul6_zero_left
#print axioms row_zero_filter
#print axioms dense_from_sparse
end RR1296Direct522SparseBridge
