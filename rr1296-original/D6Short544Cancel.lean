import D6Short544Small
import D6DirectOriginalNormalizationCore
namespace D6Short544Cancel
open D6Short544Anchor D6Short544Small D6Short544Coeff D6RankListShortCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {L:Type}[Lean.Grind.Field L]
theorem actual_new_cancel (e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(Z:Nat→L)
 (hNew:∀r∈List.range 21,dot (List.range 21) (newA e u i r) Z=0)
 (r:Nat)(hr:r<21):Z r=0:=by
 have U:∀r∈List.range 21,dot (List.range 21) (updateList (oldA e u i) S (V e u i) r) Z=0:=by
   intro r hr
   rw [←hNew r hr]
   apply dot_congr _ _ _ _ _
   · intro j hj;exact (actual_update e u i r j (List.mem_range.mp hr)).symm
   · intro j hj;rfl
 apply new_cancel_of_small_left (List.range 21) S List.nodup_range (by decide) (oldA e u i) (oldC e u i) (V e u i) (CB e u i) (d0 e) (e.f normInt) Z _ _ _ U _ _ r (List.mem_range.mpr hr)
 · intro p hp
   have H:p=9:=by simpa [S] using hp
   rw [H];decide
 · intro a ha c hc;exact old_left e u i hu hi a c ha hc
 · intro a ha c hc;exact small_left e u i hu hi a c ha hc
 · intro z h
   change D6Short543Reusable.reusableD e*z=0 at h
   rw [←D6Short543ReusableCoeff.reusableDI_eval] at h
   exact D6DirectNormalizedReferenceField.integer_scale_cancel e D6Short543ReusableCoeff.reusableDI (by decide) _ h
 · intro z h;exact D6DirectNormalizedReferenceField.integer_scale_cancel e normInt norm_nonzero z h
theorem source_kernel_cancel (e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(Z:Nat→L)
 (hAv:∀r:Nat,r<21→sumR ((List.range 21).map (fun k=>eval6 u i (map6 e (D6Direct544Source.sourceRow r k))*Z k))=0)
 (r:Nat)(hr:r<21):Z r=0:=by
 apply actual_new_cancel e u i hu hi Z _ r hr
 intro r hr
 have E:dot (List.range 21) (newA e u i r) Z=
    sumR ((List.range 21).map (fun k=>eval6 u i (map6 e (D6Direct544Source.sourceRow r k))*Z k)):=by
   unfold dot; apply sumR_congr
   intro j hj
   unfold newA D6Short544Anchor.ev
   rw [D6Direct544Source.rowAt_source r j (List.mem_range.mp hr) (by have H:=List.mem_range.mp hj;omega)]
 rw [E];exact hAv r (List.mem_range.mp hr)
#print axioms actual_new_cancel
#print axioms source_kernel_cancel
end D6Short544Cancel
