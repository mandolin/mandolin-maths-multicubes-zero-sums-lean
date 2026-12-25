import D6Short548Small
import D6DirectOriginalNormalizationCore
namespace D6Short548Cancel
open D6Short548Anchor D6Short548Small D6Short548Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {L:Type}[Lean.Grind.Field L]
theorem actual_new_cancel (e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(Z:Nat→L)
 (hNew:∀r∈List.range 24,dot (List.range 24) (newA e u i r) Z=0)
 (r:Nat)(hr:r<24):Z r=0:=by
 have U:∀r∈List.range 24,dot (List.range 24) (updateList (oldA e u i) S (V e u i) r) Z=0:=by
   intro r hr
   rw [←hNew r hr]
   apply dot_congr _ _ _ _ _
   · intro j hj;exact (actual_update e u i r j (List.mem_range.mp hr) (by have H:=List.mem_range.mp hj;omega)).symm
   · intro j hj;rfl
 apply new_cancel_of_small_left (List.range 24) S List.nodup_range (by decide) (oldA e u i) (oldC e u i) (V e u i) (CB e u i) (d0 e u i) (e.f normInt) Z _ _ _ U _ _ r (List.mem_range.mpr hr)
 · intro p hp
   have H:p=10:=by simpa [S] using hp
   rw [H];decide
 · intro a ha c hc;exact old_left e u i hu hi a c ha hc
 · intro a ha c hc;exact small_left e u i hu hi a c ha hc
 · intro z h
   have E:e.f D6Short547ReusableCoeff.reusableDI=d0 e u i:=D6Short547ReusableCoeff.reusableDI_eval e
   rw [←E] at h
   exact D6DirectNormalizedReferenceField.integer_scale_cancel e D6Short547ReusableCoeff.reusableDI (by decide) z h
 · intro z h;exact D6DirectNormalizedReferenceField.integer_scale_cancel e normInt norm_nonzero z h
theorem source_kernel_cancel (e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(Z:Nat→L)
 (hAv:∀r:Nat,r<24→sumR ((List.range 24).map (fun k=>eval6 u i (map6 e (D6Direct548Source.sourceRow r k))*Z k))=0)
 (r:Nat)(hr:r<24):Z r=0:=by
 apply actual_new_cancel e u i hu hi Z _ r hr
 intro r hr
 have E:dot (List.range 24) (newA e u i r) Z=
    sumR ((List.range 24).map (fun k=>eval6 u i (map6 e (D6Direct548Source.sourceRow r k))*Z k)):=by
   unfold dot; apply sumR_congr
   intro j hj
   unfold newA D6Short548Anchor.ev
   rw [D6Direct548Source.rowAt_source r j (List.mem_range.mp hr) (by have H:=List.mem_range.mp hj;omega)]
 rw [E];exact hAv r (List.mem_range.mp hr)
#print axioms actual_new_cancel
#print axioms source_kernel_cancel
end D6Short548Cancel
