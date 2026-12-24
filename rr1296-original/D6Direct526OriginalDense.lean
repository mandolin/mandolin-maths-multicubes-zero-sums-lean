import D6DirectOriginalDenseCore
import D6Direct526IntegralPivotAll
import D6Direct526SourceAll
namespace D6Direct526OriginalDense
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3SparseDenseLookup D6DirectOriginalDenseCore RR1296D3DenseCancellation
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
 RR1296Portable.finForallDecidable n p d
theorem support_left:∀r:Fin 21,supportOK 21 (D6Direct526IntegralPivotData.CRow r.val):=by decide +kernel
theorem support_right:∀r:Fin 21,supportOK 21 ((D6Direct526IntegralPivotData.ARow r.val).filter (fun z=>decide (z.1<21))):=by decide +kernel
theorem rowAt_source (r j:Nat)(hr:r<21)(hj:j<45):
 D6Direct526Data.rowAt r j=D6Direct526Source.sourceRow r j:=by
 unfold D6Direct526Data.rowAt
 rw [←D6Direct526SourceAll.actual_source_sparse r hr]
 unfold D6Direct526SourceAll.sparseRow D6Direct526SourceAll.denseRow
 rw [lookup_filtered_map _ _ _ List.nodup_range,if_pos (List.mem_range.mpr hj)]
theorem pivot_source (r j:Nat)(hr:r<21)(hj:j<21):
 D6Direct526IntegralPivotData.A r j=D6Direct526Source.sourceRow r j:=by
 rw [D6Direct526IntegralPivotData.A_eq r j hr]
 exact rowAt_source r j hr (by omega)
variable {K:Type}[Lean.Grind.CommRing K]
theorem dense_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<21)(hc:c<21):
 sumR ((List.range 21).map (fun j=>eval6 u i (map6 e (D6Direct526IntegralPivotData.C r j))*
    e.f (D6Direct526IntegralPivotData.oneScale j)*eval6 u i (map6 e (D6Direct526IntegralPivotData.A j c)))) =
 if r=c then e.f D6Direct526IntegralPivotData.D else 0 := by
 have Q:= D6Direct526IntegralPivotAll.eval_left e u i hu hi r c hr hc
 have hs:=support_left ⟨r,hr⟩
 rw [scalarRow_lookup_dense _ (List.range 21) _ _ _ _ _ List.nodup_range hs.1 (support_inside _ _ hs)] at Q
 exact Q
theorem dense_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<21)(hc:c<21):
 sumR ((List.range 21).map (fun j=>eval6 u i (map6 e (D6Direct526IntegralPivotData.A r j))*
    e.f (D6Direct526IntegralPivotData.oneScale j)*eval6 u i (map6 e (D6Direct526IntegralPivotData.C j c)))) =
 if r=c then e.f D6Direct526IntegralPivotData.D else 0 := by
 have Q:= D6Direct526IntegralPivotAll.eval_right e u i hu hi r c hr hc
 have hs:=support_right ⟨r,hr⟩
 rw [scalarRow_lookup_dense _ (List.range 21) _ _ _ _ _ List.nodup_range hs.1 (support_inside _ _ hs)] at Q
 have H : ((List.range 21).map (fun j=>eval6 u i (map6 e (D6Direct522Data.lookup j
    ((D6Direct526IntegralPivotData.ARow r).filter (fun z=>decide (z.1<21)))))*e.f (D6Direct526IntegralPivotData.oneScale j)*
      eval6 u i (map6 e (D6Direct526IntegralPivotData.C j c)))) =
    ((List.range 21).map (fun j=>eval6 u i (map6 e (D6Direct526IntegralPivotData.A r j))*e.f (D6Direct526IntegralPivotData.oneScale j)*
      eval6 u i (map6 e (D6Direct526IntegralPivotData.C j c)))) := by
   apply List.map_congr_left
   intro j hj
   rw [RR1296D3ActualPivotDense.lookup_filter_lt _ 21 j (List.mem_range.mp hj)]
   rfl
 rw [H] at Q
 exact Q
theorem actual_dense_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<21)(hk:k<24):
 sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct526Source.sourceRow r j))* e.f (D6Direct526Data.weightAt j)*eval6 u i (map6 e (D6Direct526Data.colAt j k))))=0:=by
 have Q:=D6Direct526SourceAll.source_dense_root e u i hu hi r k hr hk
 rw [scalarRow_entry_sum] at Q
 unfold D6Direct526SourceAll.denseRow at Q
 rw [List.map_map] at Q
 exact Q
theorem source_kernel_cancel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(v:Nat→K)
 (hAv:∀r:Nat,r<21→sumR ((List.range 21).map (fun k=>eval6 u i (map6 e (D6Direct526Source.sourceRow r k))*v k))=0)
 (r:Nat)(hr:r<21):e.f D6Direct526IntegralPivotData.D * v r=0:=by
 let A:=fun r k=>eval6 u i (map6 e (D6Direct526Source.sourceRow r k))
 let C:=fun r j=>eval6 u i (map6 e (D6Direct526IntegralPivotData.C r j))
 apply dense_left_cancel (List.range 21) A C (e.f D6Direct526IntegralPivotData.D) v List.nodup_range _ _ r (List.mem_range.mpr hr)
 · intro r' hr' k hk
   have H:=dense_left e u i hu hi r' k (List.mem_range.mp hr') (List.mem_range.mp hk)
   have E:sumR ((List.range 21).map (fun j=>C r' j*A j k))=
       sumR ((List.range 21).map (fun j=>eval6 u i (map6 e (D6Direct526IntegralPivotData.C r' j))*e.f (D6Direct526IntegralPivotData.oneScale j)*eval6 u i (map6 e (D6Direct526IntegralPivotData.A j k)))):=by
     apply sumR_congr
     intro j hj
     unfold A C D6Direct526IntegralPivotData.oneScale
     rw [e.one,Lean.Grind.Semiring.mul_one,pivot_source j k (List.mem_range.mp hj) (List.mem_range.mp hk)]
   rw [E];exact H
 · intro r' hr'
   exact hAv r' (List.mem_range.mp hr')
#print axioms support_left
#print axioms support_right
#print axioms rowAt_source
#print axioms pivot_source
#print axioms dense_left
#print axioms dense_right
#print axioms actual_dense_kernel
#print axioms source_kernel_cancel
end D6Direct526OriginalDense

