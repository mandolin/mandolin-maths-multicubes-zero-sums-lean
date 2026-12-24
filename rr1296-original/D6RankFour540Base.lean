import D6DirectOriginalNormalizationCore
import D6RankFour540Det2
import D6Direct540Free
namespace D6RankFour540Base
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
theorem newA_source (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<18)(hc:c<42):
 D6RankFour540.newA e u i r c=eval6 u i (map6 e (D6Direct540Source.sourceRow r c)):=by
 unfold D6RankFour540.newA D6RankFour540.ev
 rw [D6Direct540SourceAll.rowAt_source r c hr hc]
theorem source_kernel_cancel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(v:Nat→K)
 (hAv:∀r:Nat,r<18→sumR ((List.range 18).map (fun k=>eval6 u i (map6 e (D6Direct540Source.sourceRow r k))*v k))=0)
 (r:Nat)(hr:r<18):(D6RankFour540.scale e u i)*v r=0:=by
 let A:=fun r k=>eval6 u i (map6 e (D6Direct540Source.sourceRow r k))
 let C:=D6RankFour540.updC e u i
 let d:=D6RankFour540.scale e u i
 apply dense_left_cancel (List.range 18) A C d v List.nodup_range _ _ r (List.mem_range.mpr hr)
 · intro r' hr' k hk
   have H:=D6RankFour540.actual_left e u i hu hi r' k (List.mem_range.mp hr') (List.mem_range.mp hk)
   have E:sumR ((List.range 18).map (fun j=>C r' j*A j k))=
       D6RankTwoCore.dot (List.range 18) (D6RankFour540.updC e u i r') (fun j=>D6RankFour540.newA e u i j k):=by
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
 e.f (D6Direct540Data.weightAt j)*eval6 u i (map6 e (D6Direct540Data.colAt j k))
theorem physical_free_eval (e:Emb Int K)(u i:K)(j k:Nat)(hj:j<24)(hk:k<24):
 physical e u i k (18+j)=if j=k then e.f (D6Direct540Data.lc[k]?.getD 0) else 0:=by
 have h:=congrArg (fun z=>eval6 u i (map6 e z)) (D6Direct540Free.free_block j k hj hk)
 rw [map6_scale,eval6_scale] at h
 change physical e u i k (18+j)=_ at h
 by_cases H:j=k
 · rw [if_pos H] at h ⊢
   have S:eval6 u i (map6 e (D6Direct540Free.scalar6 (D6Direct540Data.lc[k]?.getD 0)))=e.f (D6Direct540Data.lc[k]?.getD 0):=by
     simp [D6Direct540Free.scalar6,map6,map3,eval6,eval3,zero3,e.zero];grind
   rw [S] at h
   exact h
 · rw [if_neg H,map6_zero,eval6_zero] at h
   simpa only [if_neg H] using h
theorem field_scale_cancel {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(z:L)
 (hz:D6RankFour540.scale e u i*z=0):z=0:=by
 rw [D6RankFour540.scale_product] at hz
 unfold D6RankFour540.d0 at hz
 have H0:e.f RR1296D3Pivot522IntegralData.D*(D6RankFour540.det1 e u i*(D6RankFour540.detNext e u i*z))=0:=by grind
 have H1:=D6DirectNormalizedReferenceField.integer_scale_cancel e RR1296D3Pivot522IntegralData.D (by decide) _ H0
 have N1:=D6RankFour540Det1.norm1_eval e u i hu hi
 have Q1:e.f D6RankFour540Det1.normInt1*(D6RankFour540.detNext e u i*z)=0:=by
   rw [←N1]
   calc
     _=(D6RankFour540.det1 e u i*(D6RankFour540.detNext e u i*z))*D6RankTwo538.ev e u i D6RankFour540Det1.normAdj1:=by grind
     _=0:=by rw [H1];grind
 have H2:=D6DirectNormalizedReferenceField.integer_scale_cancel e D6RankFour540Det1.normInt1 D6RankFour540Det1.norm1_nonzero _ Q1
 have N2:=D6RankFour540Det2.norm2_eval e u i hu hi
 have Q2:e.f D6RankFour540Det2.normInt2*z=0:=by
   rw [←N2]
   calc
     _=(D6RankFour540.detNext e u i*z)*D6RankTwo538.ev e u i D6RankFour540Det2.normAdj2:=by grind
     _=0:=by rw [H2];grind
 exact D6DirectNormalizedReferenceField.integer_scale_cancel e D6RankFour540Det2.normInt2 D6RankFour540Det2.norm2_nonzero z Q2
#print axioms newA_source
#print axioms source_kernel_cancel
#print axioms physical_free_eval
#print axioms field_scale_cancel
end D6RankFour540Base
