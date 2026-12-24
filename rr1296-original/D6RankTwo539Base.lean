import D6DirectOriginalNormalizationCore
import D6RankTwo539Det
import D6Direct539Free
namespace D6RankTwo539Base
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
theorem newA_source (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<27)(hc:c<51):
 D6RankTwo539.newA e u i r c=eval6 u i (map6 e (D6Direct539Source.sourceRow r c)):=by
 unfold D6RankTwo539.newA D6RankTwo539.ev
 rw [D6Direct539Source.rowAt_source r c hr hc]
theorem source_kernel_cancel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(v:Nat→K)
 (hAv:∀r:Nat,r<27→sumR ((List.range 27).map (fun k=>eval6 u i (map6 e (D6Direct539Source.sourceRow r k))*v k))=0)
 (r:Nat)(hr:r<27):(e.f D6Direct536IntegralPivotData.D*D6RankTwo539.det e u i)*v r=0:=by
 let A:=fun r k=>eval6 u i (map6 e (D6Direct539Source.sourceRow r k))
 let C:=D6RankTwo539.updC e u i
 let d:=e.f D6Direct536IntegralPivotData.D*D6RankTwo539.det e u i
 apply dense_left_cancel (List.range 27) A C d v List.nodup_range _ _ r (List.mem_range.mpr hr)
 · intro r' hr' k hk
   have H:=D6RankTwo539.actual_left e u i hu hi r' k (List.mem_range.mp hr') (List.mem_range.mp hk)
   have E:sumR ((List.range 27).map (fun j=>C r' j*A j k))=
       D6RankTwoCore.dot (List.range 27) (D6RankTwo539.updC e u i r') (fun j=>D6RankTwo539.newA e u i j k):=by
     unfold D6RankTwoCore.dot
     apply sumR_congr
     intro j hj
     unfold A C
     dsimp only
     rw [newA_source e u i j k (List.mem_range.mp hj) (by have H:=List.mem_range.mp hk;omega)]
   rw [E,H]
   unfold D6RankTwoCore.δ d
   by_cases h:r'=k <;> simp [h] <;> grind
 · intro r' hr';exact hAv r' (List.mem_range.mp hr')
def physical (e:Emb Int K)(u i:K)(k j:Nat):K:=
 e.f (D6Direct539Data.weightAt j)*eval6 u i (map6 e (D6Direct539Data.colAt j k))
theorem physical_free_eval (e:Emb Int K)(u i:K)(j k:Nat)(hj:j<24)(hk:k<24):
 physical e u i k (27+j)=if j=k then e.f (D6Direct539Data.lc[k]?.getD 0) else 0:=by
 have h:=congrArg (fun z=>eval6 u i (map6 e z)) (D6Direct539Free.free_block j k hj hk)
 rw [map6_scale,eval6_scale] at h
 change physical e u i k (27+j)=_ at h
 by_cases H:j=k
 · rw [if_pos H] at h ⊢
   have S:eval6 u i (map6 e (D6Direct539Free.scalar6 (D6Direct539Data.lc[k]?.getD 0)))=e.f (D6Direct539Data.lc[k]?.getD 0):=by
     simp [D6Direct539Free.scalar6,map6,map3,eval6,eval3,zero3,e.zero];grind
   rw [S] at h
   exact h
 · rw [if_neg H,map6_zero,eval6_zero] at h
   simpa only [if_neg H] using h
theorem field_scale_cancel {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(z:L)
 (hz:(e.f D6Direct536IntegralPivotData.D*D6RankTwo539.det e u i)*z=0):z=0:=by
 have E:e.f D6Direct536IntegralPivotData.D*(D6RankTwo539.det e u i*z)=0:=by grind
 have H:=D6DirectNormalizedReferenceField.integer_scale_cancel e D6Direct536IntegralPivotData.D (by decide) _ E
 have Hnorm:=D6RankTwo539Det.norm_eval e u i hu hi
 have J:e.f D6RankTwo539Det.normInt*z=0:=by
   rw [←Hnorm]
   calc
     D6RankTwo539.det e u i*D6RankTwo539.ev e u i D6RankTwo539Det.normAdj*z
         = (D6RankTwo539.det e u i*z)*D6RankTwo539.ev e u i D6RankTwo539Det.normAdj := by grind
     _ = 0 := by rw [H];grind
 exact D6DirectNormalizedReferenceField.integer_scale_cancel e D6RankTwo539Det.normInt D6RankTwo539Det.norm_nonzero z J
#print axioms newA_source
#print axioms source_kernel_cancel
#print axioms physical_free_eval
#print axioms field_scale_cancel
end D6RankTwo539Base
