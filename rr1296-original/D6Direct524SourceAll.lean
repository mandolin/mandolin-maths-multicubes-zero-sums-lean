import D6Direct524SourceRows0
import D6Direct524SourceRows1
import D6Direct524SourceRows2
import D6Direct524SourceRows3
import D6Direct524SourceRows4
import D6Direct524SourceRows5
import D6Direct524SourceRows6
import D6Direct524All
namespace D6Direct524SourceAll
open D6Direct524Sparse D6Direct524Data D6DirectWeightedBasisCore D6InjectiveRing
open D6Direct524SourceRows0
open D6Direct524SourceRows1
open D6Direct524SourceRows2
open D6Direct524SourceRows3
open D6Direct524SourceRows4
open D6Direct524SourceRows5
open D6Direct524SourceRows6
set_option maxRecDepth 30000
theorem actual_source_sparse (r:Nat)(hr:r<21):sparseRow r=rows[r]?.getD []:=by
 have h:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h];exact source_row0
 · rw [h];exact source_row1
 · rw [h];exact source_row2
 · rw [h];exact source_row3
 · rw [h];exact source_row4
 · rw [h];exact source_row5
 · rw [h];exact source_row6
 · rw [h];exact source_row7
 · rw [h];exact source_row8
 · rw [h];exact source_row9
 · rw [h];exact source_row10
 · rw [h];exact source_row11
 · rw [h];exact source_row12
 · rw [h];exact source_row13
 · rw [h];exact source_row14
 · rw [h];exact source_row15
 · rw [h];exact source_row16
 · rw [h];exact source_row17
 · rw [h];exact source_row18
 · rw [h];exact source_row19
 · rw [h];exact source_row20
theorem source_dense_all (r k:Nat)(hr:r<21)(hk:k<24):rowDotRec (denseRow r) weightAt (fun j=>colAt j k)=zero6:=by
 rw [←RR1296Direct522SparseBridge.row_zero_filter (denseRow r) weightAt (fun j=>colAt j k)]
 change rowDotRec (sparseRow r) weightAt (fun j=>colAt j k)=zero6
 rw [actual_source_sparse r hr]
 exact D6Direct524Checks.direct524_all r k hr hk
theorem source_dense_root {S:Type}[Lean.Grind.CommRing S](e:Emb Int S)(u i:S)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<21)(hk:k<24):
 scalarRow ((denseRow r).map (fun z=>(z.1,map6 e z.2))) (fun j=>e.f (weightAt j)) (fun j=>map6 e (colAt j k)) u i=0:=
 certified_weighted_row e (denseRow r) weightAt (fun j=>colAt j k) (source_dense_all r k hr hk) u i hu hi
#print axioms actual_source_sparse
#print axioms source_dense_all
#print axioms source_dense_root
end D6Direct524SourceAll

