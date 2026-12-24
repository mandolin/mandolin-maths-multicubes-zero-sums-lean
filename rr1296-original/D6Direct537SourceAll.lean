import D6Direct537SourceBinding
import D6Direct537All
namespace D6Direct537SourceAll
open D6Direct537Data D6Direct537Source D6Direct537SourceBinding D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3SparseDenseLookup D6DirectOriginalDenseCore RR1296D3DenseCancellation RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem rowAt_source (r j:Nat)(hr:r<27)(hj:j<51):rowAt r j=sourceRow r j:= D6Direct537SourceBinding.rowAt_source r j hr hj
theorem support_rows (r:Nat)(hr:r<27):supportOK 51 (rows[r]?.getD []):= D6Direct537SourceBinding.support_rows r hr
theorem actual_dense_kernel {K:Type}[Lean.Grind.CommRing K](e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<27)(hk:k<24):
 sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (sourceRow r j))* e.f (weightAt j)*eval6 u i (map6 e (colAt j k))))=0:=by
 have H:=certified_weighted_row e (rows[r]?.getD []) weightAt (fun j=>colAt j k) (D6Direct537Checks.direct537_all r k hr hk) u i hu hi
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
end D6Direct537SourceAll