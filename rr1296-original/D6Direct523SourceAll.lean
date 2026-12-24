import D6Direct523Source
namespace D6Direct523SourceAll
open D6Direct523Source D6Direct523 D6DirectWeightedBasisCore D6InjectiveRing
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def denseRow (r:Nat):List (Nat×Six Int):=(List.range 42).map (fun j=>(j,sourceRow r j))
def sparseRow (r:Nat):List (Nat×Six Int):=(denseRow r).filter (fun z=>!decide (z.2 = (zero6:Six Int)))
theorem denseRow_old (r:Nat)(hr:r<18)(h9:r≠9):
 denseRow r=RR1296Direct522SparseBridge.denseRow (oldIndex r):=by
 unfold denseRow RR1296Direct522SparseBridge.denseRow
 have h:(fun j:Nat=>(j,sourceRow r j))=(fun j:Nat=>(j,RR1296Direct522SourceShape.sourceRow (oldIndex r) j)):=by funext j;rw [sourceRow_old r j hr h9]
 rw [h]
theorem sparseRow_old (r:Nat)(hr:r<18)(h9:r≠9):
 sparseRow r=RR1296Direct522SparseBridge.sparseRow (oldIndex r):=by
 unfold sparseRow RR1296Direct522SparseBridge.sparseRow
 rw [denseRow_old r hr h9]
theorem source_sparse9 : sparseRow 9=row 9:=by decide +kernel
theorem source_sparse_all (r:Nat)(hr:r<18):sparseRow r=row r:=by
 by_cases h9:r=9
 · rw [h9];exact source_sparse9
 · have h:oldIndex r<18:=by unfold oldIndex;split <;> omega
   rw [sparseRow_old r hr h9,RR1296Direct522SourceAll.actual_source_sparse (oldIndex r) h]
   simp [row,h9]
theorem source_dense_all (r k:Nat)(hr:r<18)(hk:k<24):rowDotRec (denseRow r) weightAt (fun j=>colAt j k)=zero6:=by
 rw [←RR1296Direct522SparseBridge.row_zero_filter (denseRow r) weightAt (fun j=>colAt j k)]
 change rowDotRec (sparseRow r) weightAt (fun j=>colAt j k)=zero6
 rw [source_sparse_all r hr]
 exact D6Direct523Checks.direct523_all r k hr hk
theorem source_dense_root {S:Type}[Lean.Grind.CommRing S](e:Emb Int S)(u i:S)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<18)(hk:k<24):
 scalarRow ((denseRow r).map (fun z=>(z.1,map6 e z.2))) (fun j=>e.f (weightAt j)) (fun j=>map6 e (colAt j k)) u i=0:=
 certified_weighted_row e (denseRow r) weightAt (fun j=>colAt j k) (source_dense_all r k hr hk) u i hu hi
#print axioms denseRow_old
#print axioms sparseRow_old
#print axioms source_sparse9
#print axioms source_sparse_all
#print axioms source_dense_all
#print axioms source_dense_root
end D6Direct523SourceAll

