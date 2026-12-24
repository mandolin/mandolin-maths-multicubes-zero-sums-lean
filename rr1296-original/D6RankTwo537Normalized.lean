import D6DirectOriginalNormalizationCore
import D6RankTwo537Det
import D6Direct537Free
namespace D6RankTwo537Normalized
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
theorem newA_source (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<27)(hc:c<51):
 D6RankTwo537.newA e u i r c=eval6 u i (map6 e (D6Direct537Source.sourceRow r c)):=by
 unfold D6RankTwo537.newA D6RankTwo537.ev
 rw [D6Direct537SourceBinding.rowAt_source r c hr hc]
theorem source_kernel_cancel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(v:Nat→K)
 (hAv:∀r:Nat,r<27→sumR ((List.range 27).map (fun k=>eval6 u i (map6 e (D6Direct537Source.sourceRow r k))*v k))=0)
 (r:Nat)(hr:r<27):(e.f D6Direct536IntegralPivotData.D*D6RankTwo537.det e u i)*v r=0:=by
 let A:=fun r k=>eval6 u i (map6 e (D6Direct537Source.sourceRow r k))
 let C:=D6RankTwo537.updC e u i
 let d:=e.f D6Direct536IntegralPivotData.D*D6RankTwo537.det e u i
 apply dense_left_cancel (List.range 27) A C d v List.nodup_range _ _ r (List.mem_range.mpr hr)
 · intro r' hr' k hk
   have H:=D6RankTwo537.actual_left e u i hu hi r' k (List.mem_range.mp hr') (List.mem_range.mp hk)
   have E:sumR ((List.range 27).map (fun j=>C r' j*A j k))=
       D6RankTwoCore.dot (List.range 27) (D6RankTwo537.updC e u i r') (fun j=>D6RankTwo537.newA e u i j k):=by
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
 e.f (D6Direct537Data.weightAt j)*eval6 u i (map6 e (D6Direct537Data.colAt j k))
theorem physical_free_eval (e:Emb Int K)(u i:K)(j k:Nat)(hj:j<24)(hk:k<24):
 physical e u i k (27+j)=if j=k then e.f (D6Direct537Data.lc[k]?.getD 0) else 0:=by
 have h:=congrArg (fun z=>eval6 u i (map6 e z)) (D6Direct537Free.free_block j k hj hk)
 rw [map6_scale,eval6_scale] at h
 change physical e u i k (27+j)=_ at h
 by_cases H:j=k
 · rw [if_pos H] at h ⊢
   have S:eval6 u i (map6 e (D6Direct537Free.scalar6 (D6Direct537Data.lc[k]?.getD 0)))=e.f (D6Direct537Data.lc[k]?.getD 0):=by
     simp [D6Direct537Free.scalar6,map6,map3,eval6,eval3,zero3,e.zero];grind
   rw [S] at h
   exact h
 · rw [if_neg H,map6_zero,eval6_zero] at h
   simpa only [if_neg H] using h
theorem actual_physical_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<27)(hk:k<24):
 sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*physical e u i k j))=0:=by
 have H:=D6Direct537SourceAll.actual_dense_kernel e u i hu hi r k hr hk
 have E:sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*physical e u i k j)) =
   sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*e.f (D6Direct537Data.weightAt j)*eval6 u i (map6 e (D6Direct537Data.colAt j k)))):=by
   apply sumR_congr
   intro j hj
   unfold physical
   grind
 rw [E];exact H
theorem compare_physical_normalized (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (27+j)=if j=k then 1 else 0)
 (j:Nat)(hj:j<51):
 (e.f D6Direct536IntegralPivotData.D*D6RankTwo537.det e u i) * (physical e u i k j-e.f (D6Direct537Data.lc[k]?.getD 0)*v j)=0:=by
 let c:=e.f (D6Direct537Data.lc[k]?.getD 0)
 let x:=physical e u i k
 let y:=fun j=>c*v j
 have hx:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*x j))=0:=by
   intro r hr;exact actual_physical_kernel e u i hu hi r k hr hk
 have hy:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*y j))=0:=by
   intro r hr
   have E:sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*y j))=
      c*sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*v j)):=by
     rw [←sumR_mul_left]
     apply sumR_congr
     intro j hj
     unfold y
     grind
   rw [E,hv r hr];grind
 have hf:∀j:Nat,27≤j→j<51→x j=y j:=by
   intro j hj htop
   let s:=j-27
   have hb:s<24:=by dsimp [s];omega
   have hh:j=27+s:=by dsimp [s];omega
   rw [hh]
   unfold x y
   rw [physical_free_eval e u i s k hb hk,hfree s hb]
   by_cases H:s=k <;> simp [H,c] <;> grind
 change (e.f D6Direct536IntegralPivotData.D*D6RankTwo537.det e u i)*(x j-y j)=0
 by_cases h:j<27
 · have Hprefix:∀r:Nat,r<27→sumR ((List.range 27).map (fun k=>eval6 u i (map6 e (D6Direct537Source.sourceRow r k))*(x k-y k)))=0:=by
     intro r hr
     exact prefix_difference_zero 27 24 (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))) x y (hx r hr) (hy r hr) hf
   exact source_kernel_cancel e u i hu hi (fun j=>x j-y j) Hprefix j h
 · rw [hf j (by omega) hj];grind
theorem normalized_reference_exact (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (27+j)=if j=k then 1 else 0)
 (hcancel:∀z:K,(e.f D6Direct536IntegralPivotData.D*D6RankTwo537.det e u i)*z=0→z=0)(j:Nat)(hj:j<51):
 physical e u i k j=e.f (D6Direct537Data.lc[k]?.getD 0)*v j:=by
 have H:=hcancel _ (compare_physical_normalized e u i hu hi k hk v hv hfree j hj)
 grind
#print axioms newA_source
#print axioms source_kernel_cancel
#print axioms physical_free_eval
#print axioms actual_physical_kernel
#print axioms compare_physical_normalized
#print axioms normalized_reference_exact

theorem field_scale_cancel {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(z:L)
 (hz:(e.f D6Direct536IntegralPivotData.D*D6RankTwo537.det e u i)*z=0):z=0:=by
 have E:e.f D6Direct536IntegralPivotData.D*(D6RankTwo537.det e u i*z)=0:=by grind
 have H:=D6DirectNormalizedReferenceField.integer_scale_cancel e D6Direct536IntegralPivotData.D (by decide) _ E
 have Hnorm:=D6RankTwo537Det.norm_eval e u i hu hi
 have J:e.f D6RankTwo537Det.normInt*z=0:=by
   rw [←Hnorm]
   calc
     D6RankTwo537.det e u i*D6RankTwo537.ev e u i D6RankTwo537Det.normAdj*z
         = (D6RankTwo537.det e u i*z)*D6RankTwo537.ev e u i D6RankTwo537Det.normAdj := by grind
     _ = 0 := by rw [H];grind
 exact D6DirectNormalizedReferenceField.integer_scale_cancel e D6RankTwo537Det.normInt D6RankTwo537Det.norm_nonzero z J
theorem normalized_reference537_field {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→L)
 (hv:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (27+j)=if j=k then 1 else 0)(j:Nat)(hj:j<51):
 physical e u i k j=e.f (D6Direct537Data.lc[k]?.getD 0)*v j:=by
 apply normalized_reference_exact e u i hu hi k hk v hv hfree _ j hj
 exact field_scale_cancel e u i hu hi
#print axioms field_scale_cancel
#print axioms normalized_reference537_field
end D6RankTwo537Normalized
