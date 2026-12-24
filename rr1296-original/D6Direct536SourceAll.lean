import D6Direct536SourceRow0
import D6Direct536SourceRow1
import D6Direct536SourceRow2
import D6Direct536SourceRow3
import D6Direct536SourceRow4
import D6Direct536SourceRow5
import D6Direct536SourceRow6
import D6Direct536SourceRow7
import D6Direct536SourceRow8
import D6Direct536SourceRow9
import D6Direct536SourceRow10
import D6Direct536SourceRow11
import D6Direct536SourceRow12
import D6Direct536SourceRow13
import D6Direct536SourceRow14
import D6Direct536SourceRow15
import D6Direct536SourceRow16
import D6Direct536SourceRow17
import D6Direct536SourceRow18
import D6Direct536SourceRow19
import D6Direct536SourceRow20
import D6Direct536SourceRow21
import D6Direct536SourceRow22
import D6Direct536SourceRow23
import D6Direct536SourceRow24
import D6Direct536SourceRow25
import D6Direct536SourceRow26
import D6Direct536All
import D6DirectOriginalDenseCore
import RR1296D3DenseCancellation
namespace D6Direct536SourceAll
open D6Direct536Data D6Direct536Source D6Direct536SourceRows D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3SparseDenseLookup D6DirectOriginalDenseCore RR1296D3DenseCancellation RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem rowAt_source (r j:Nat)(hr:r<27)(hj:j<51):rowAt r j=sourceRow r j:=by
 have h:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h];exact source0 j hj
 · rw [h];exact source1 j hj
 · rw [h];exact source2 j hj
 · rw [h];exact source3 j hj
 · rw [h];exact source4 j hj
 · rw [h];exact source5 j hj
 · rw [h];exact source6 j hj
 · rw [h];exact source7 j hj
 · rw [h];exact source8 j hj
 · rw [h];exact source9 j hj
 · rw [h];exact source10 j hj
 · rw [h];exact source11 j hj
 · rw [h];exact source12 j hj
 · rw [h];exact source13 j hj
 · rw [h];exact source14 j hj
 · rw [h];exact source15 j hj
 · rw [h];exact source16 j hj
 · rw [h];exact source17 j hj
 · rw [h];exact source18 j hj
 · rw [h];exact source19 j hj
 · rw [h];exact source20 j hj
 · rw [h];exact source21 j hj
 · rw [h];exact source22 j hj
 · rw [h];exact source23 j hj
 · rw [h];exact source24 j hj
 · rw [h];exact source25 j hj
 · rw [h];exact source26 j hj
theorem support_rows (r:Nat)(hr:r<27):supportOK 51 (rows[r]?.getD []):=by
 have h:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,r0_exact];decide +kernel
 · rw [h,r1_exact];decide +kernel
 · rw [h,r2_exact];decide +kernel
 · rw [h,r3_exact];decide +kernel
 · rw [h,r4_exact];decide +kernel
 · rw [h,r5_exact];decide +kernel
 · rw [h,r6_exact];decide +kernel
 · rw [h,r7_exact];decide +kernel
 · rw [h,r8_exact];decide +kernel
 · rw [h,r9_exact];decide +kernel
 · rw [h,r10_exact];decide +kernel
 · rw [h,r11_exact];decide +kernel
 · rw [h,r12_exact];decide +kernel
 · rw [h,r13_exact];decide +kernel
 · rw [h,r14_exact];decide +kernel
 · rw [h,r15_exact];decide +kernel
 · rw [h,r16_exact];decide +kernel
 · rw [h,r17_exact];decide +kernel
 · rw [h,r18_exact];decide +kernel
 · rw [h,r19_exact];decide +kernel
 · rw [h,r20_exact];decide +kernel
 · rw [h,r21_exact];decide +kernel
 · rw [h,r22_exact];decide +kernel
 · rw [h,r23_exact];decide +kernel
 · rw [h,r24_exact];decide +kernel
 · rw [h,r25_exact];decide +kernel
 · rw [h,r26_exact];decide +kernel
theorem actual_dense_kernel {K:Type}[Lean.Grind.CommRing K](e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<27)(hk:k<24):
 sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (sourceRow r j))* e.f (weightAt j)*eval6 u i (map6 e (colAt j k))))=0:=by
 have H:=certified_weighted_row e (rows[r]?.getD []) weightAt (fun j=>colAt j k) (D6Direct536Checks.direct536_all r k hr hk) u i hu hi
 have hs:=support_rows r hr
 rw [scalarRow_lookup_dense _ (List.range 51) _ _ _ _ _ List.nodup_range hs.1 (support_inside _ _ hs)] at H
 have E:sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (sourceRow r j))*e.f (weightAt j)*eval6 u i (map6 e (colAt j k))))=
   sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct522Data.lookup j (rows[r]?.getD [])))*e.f (weightAt j)*eval6 u i (map6 e (colAt j k)))):=by
   apply sumR_congr
   intro j hj
   rw [←rowAt_source r j hr (List.mem_range.mp hj)]
   rfl
 rw [E];exact H
#print axioms rowAt_source
#print axioms support_rows
#print axioms actual_dense_kernel
end D6Direct536SourceAll