import D6Direct525Source
import D6Direct524SourceAll
import D6Direct525All
namespace D6Direct525SourceAll
open D6Direct525Source D6Direct525Data D6DirectWeightedBasisCore D6InjectiveRing
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def denseRow (r:Nat):List (Nat×Six Int):=(List.range 45).map (fun j=>(j,sourceRow r j))
def sparseRow (r:Nat):List (Nat×Six Int):=(denseRow r).filter (fun z=>!decide (z.2=(zero6:Six Int)))
theorem sparseRow_old (r:Nat)(hr:r<21)(h9:r≠9)(h10:r≠10):
 sparseRow r=D6Direct524Sparse.sparseRow r:=by
 unfold sparseRow D6Direct524Sparse.sparseRow denseRow D6Direct524Sparse.denseRow
 have h:(fun j:Nat=>(j,sourceRow r j))=(fun j:Nat=>(j,D6Direct524Source.sourceRow r j)):=by
   funext j;rw [sourceRow_old r j hr h9 h10]
 rw [h]
theorem old_rows_same (r:Nat)(hr:r<21)(h9:r≠9)(h10:r≠10):
 (D6Direct524Data.rows[r]?.getD [])=rows[r]?.getD []:=by
 have h:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,D6Direct524Data.r0_exact,r0_exact];rfl
 · rw [h,D6Direct524Data.r1_exact,r1_exact];rfl
 · rw [h,D6Direct524Data.r2_exact,r2_exact];rfl
 · rw [h,D6Direct524Data.r3_exact,r3_exact];rfl
 · rw [h,D6Direct524Data.r4_exact,r4_exact];rfl
 · rw [h,D6Direct524Data.r5_exact,r5_exact];rfl
 · rw [h,D6Direct524Data.r6_exact,r6_exact];rfl
 · rw [h,D6Direct524Data.r7_exact,r7_exact];rfl
 · rw [h,D6Direct524Data.r8_exact,r8_exact];rfl
 · exact False.elim (h9 h)
 · exact False.elim (h10 h)
 · rw [h,D6Direct524Data.r11_exact,r11_exact];rfl
 · rw [h,D6Direct524Data.r12_exact,r12_exact];rfl
 · rw [h,D6Direct524Data.r13_exact,r13_exact];rfl
 · rw [h,D6Direct524Data.r14_exact,r14_exact];rfl
 · rw [h,D6Direct524Data.r15_exact,r15_exact];rfl
 · rw [h,D6Direct524Data.r16_exact,r16_exact];rfl
 · rw [h,D6Direct524Data.r17_exact,r17_exact];rfl
 · rw [h,D6Direct524Data.r18_exact,r18_exact];rfl
 · rw [h,D6Direct524Data.r19_exact,r19_exact];rfl
 · rw [h,D6Direct524Data.r20_exact,r20_exact];rfl
theorem source_sparse9:sparseRow 9=rows[9]?.getD []:=by rw [r9_exact];decide +kernel
theorem source_sparse10:sparseRow 10=rows[10]?.getD []:=by rw [r10_exact];decide +kernel
theorem actual_source_sparse (r:Nat)(hr:r<21):sparseRow r=rows[r]?.getD []:=by
 by_cases h9:r=9
 · rw [h9];exact source_sparse9
 by_cases h10:r=10
 · rw [h10];exact source_sparse10
 rw [sparseRow_old r hr h9 h10,D6Direct524SourceAll.actual_source_sparse r hr,old_rows_same r hr h9 h10]
theorem source_dense_all (r k:Nat)(hr:r<21)(hk:k<24):rowDotRec (denseRow r) weightAt (fun j=>colAt j k)=zero6:=by
 rw [←RR1296Direct522SparseBridge.row_zero_filter (denseRow r) weightAt (fun j=>colAt j k)]
 change rowDotRec (sparseRow r) weightAt (fun j=>colAt j k)=zero6
 rw [actual_source_sparse r hr]
 exact D6Direct525Checks.direct525_all r k hr hk
theorem source_dense_root {S:Type}[Lean.Grind.CommRing S](e:Emb Int S)(u i:S)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<21)(hk:k<24):
 scalarRow ((denseRow r).map (fun z=>(z.1,map6 e z.2))) (fun j=>e.f (weightAt j)) (fun j=>map6 e (colAt j k)) u i=0:=
 certified_weighted_row e (denseRow r) weightAt (fun j=>colAt j k) (source_dense_all r k hr hk) u i hu hi
#print axioms sparseRow_old
#print axioms old_rows_same
#print axioms source_sparse9
#print axioms source_sparse10
#print axioms actual_source_sparse
#print axioms source_dense_all
#print axioms source_dense_root
end D6Direct525SourceAll

