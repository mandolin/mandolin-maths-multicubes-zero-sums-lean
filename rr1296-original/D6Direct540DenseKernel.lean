import D6Direct540SourceAll
import D6Direct540All
import D6DirectOriginalDenseCore
import RR1296D3DenseCancellation
namespace D6Direct540DenseKernel
open D6Direct540Data D6Direct540Source D6Direct540SourceAll D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3SparseDenseLookup D6DirectOriginalDenseCore RR1296D3DenseCancellation RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem support_rows (r:Nat)(hr:r<18):supportOK 42 (rows[r]?.getD []):=by
 have h:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
theorem actual_dense_kernel {K:Type}[Lean.Grind.CommRing K](e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<18)(hk:k<24):
 sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (sourceRow r j))* e.f (weightAt j)*eval6 u i (map6 e (colAt j k))))=0:=by
 have H:=certified_weighted_row e (rows[r]?.getD []) weightAt (fun j=>colAt j k) (D6Direct540Checks.direct540_all r k hr hk) u i hu hi
 have hs:=support_rows r hr
 rw [scalarRow_lookup_dense _ (List.range 42) _ _ _ _ _ List.nodup_range hs.1 (support_inside _ _ hs)] at H
 have E:sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (sourceRow r j))*e.f (weightAt j)*eval6 u i (map6 e (colAt j k))))=
   sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (D6Direct522Data.lookup j (rows[r]?.getD [])))*e.f (weightAt j)*eval6 u i (map6 e (colAt j k)))):=by
   apply sumR_congr
   intro j hj
   rw [←rowAt_source r j hr (List.mem_range.mp hj)]
   rfl
 rw [E];exact H
#print axioms support_rows
#print axioms actual_dense_kernel
end D6Direct540DenseKernel