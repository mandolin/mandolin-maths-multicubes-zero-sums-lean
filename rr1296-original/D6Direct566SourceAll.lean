import D6Direct566SourceMapAll
import D6Direct566All
import D6DirectOriginalDenseCore
import RR1296D3DenseCancellation
namespace D6Direct566SourceAll
open D6Direct566Data D6Direct566Source D6Direct566SourceRows D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3SparseDenseLookup D6DirectOriginalDenseCore RR1296D3DenseCancellation RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem rowAt_source (r j:Nat)(hr:r<33)(hj:j<57):rowAt r j=sourceRow r j:=D6Direct566SourceMapAll.rowAt_source r j hr hj
theorem support_rows (r:Nat)(hr:r<33):supportOK 57 (rows[r]?.getD []):=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=31 ∨ r=32:=by omega
 rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
 · rw [h,r27_exact];decide +kernel
 · rw [h,r28_exact];decide +kernel
 · rw [h,r29_exact];decide +kernel
 · rw [h,r30_exact];decide +kernel
 · rw [h,r31_exact];decide +kernel
 · rw [h,r32_exact];decide +kernel
theorem actual_dense_kernel {K:Type}[Lean.Grind.CommRing K](e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<33)(hk:k<24):
 sumR ((List.range 57).map (fun j=>eval6 u i (map6 e (sourceRow r j))* e.f (weightAt j)*eval6 u i (map6 e (colAt j k))))=0:=by
 have H:=certified_weighted_row e (rows[r]?.getD []) weightAt (fun j=>colAt j k) (D6Direct566Checks.direct566_all r k hr hk) u i hu hi
 have hs:=support_rows r hr
 rw [scalarRow_lookup_dense _ (List.range 57) _ _ _ _ _ List.nodup_range hs.1 (support_inside _ _ hs)] at H
 have E:sumR ((List.range 57).map (fun j=>eval6 u i (map6 e (sourceRow r j))*e.f (weightAt j)*eval6 u i (map6 e (colAt j k))))=
   sumR ((List.range 57).map (fun j=>eval6 u i (map6 e (D6Direct522Data.lookup j (rows[r]?.getD [])))*e.f (weightAt j)*eval6 u i (map6 e (colAt j k)))):=by
   apply sumR_congr
   intro j hj
   rw [←rowAt_source r j hr (List.mem_range.mp hj)]
   rfl
 rw [E];exact H
#print axioms rowAt_source
#print axioms support_rows
#print axioms actual_dense_kernel
end D6Direct566SourceAll