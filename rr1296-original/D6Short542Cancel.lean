import D6Short542Small
import D6DirectOriginalNormalizationCore
namespace D6Short542Cancel
open D6Short542Anchor D6Short542Small D6RankFourSmallCancel D6RankTwoCore D6RankFourCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {L:Type}[Lean.Grind.Field L]
theorem actual_new_cancel (e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(Z:Nat→L)
 (hNew:∀r∈List.range 21,dot (List.range 21) (newA e u i r) Z=0)
 (r:Nat)(hr:r<21):Z r=0:=by
 let J:=fun k=>dot (List.range 21) (dir e u i k) Z
 have U:∀r∈List.range 21,dot (List.range 21) (updateFour (oldA e u i) 15 16 17 18 (v e u i) (w e u i) (x e u i) (y e u i) r) Z=0:=by
   intro r hr
   rw [←hNew r hr]
   apply dot_congr _ _ _ _ _
   · intro j hj;exact (actual_update e u i r j (List.mem_range.mp hr)).symm
   · intro j hj;rfl
 have Rel:=left_relation (List.range 21) List.nodup_range (oldA e u i) (oldC e u i) Z (v e u i) (w e u i) (x e u i) (y e u i) (d0 e) 15 16 17 18 (by decide) (by decide) (by decide) (by decide) (fun r hr c hc=>old_left e u i hu hi r c hr hc) U
 have BJ:∀k∈List.range 4,dot (List.range 4) (B e u i k) J=0:=by
   intro k hmem
   have hk:=List.mem_range.mp hmem
   have E:=small_equation (List.range 21) (oldC e u i) Z (v e u i) (w e u i) (x e u i) (y e u i) (dir e u i k) (d0 e) 15 16 17 18 Rel
   change B e u i k 0*J 0+(B e u i k 1*J 1+(B e u i k 2*J 2+(B e u i k 3*J 3+0)))=0
   rw [B_eval e u i hu hi k 0 hk (by decide),B_eval e u i hu hi k 1 hk (by decide),B_eval e u i hu hi k 2 hk (by decide),B_eval e u i hu hi k 3 hk (by decide)]
   unfold J
   have K0:dir e u i 0=v e u i:=by rfl
   have K1:dir e u i 1=w e u i:=by rfl
   have K2:dir e u i 2=x e u i:=by rfl
   have K3:dir e u i 3=y e u i:=by rfl
   rw [K0,K1,K2,K3]
   have h:k=0∨k=1∨k=2∨k=3:=by omega
   rcases h with h|h|h|h <;> subst k <;> simp only [if_pos rfl,if_neg (by decide : (0:Nat)≠1),if_neg (by decide : (0:Nat)≠2),if_neg (by decide : (0:Nat)≠3),if_neg (by decide : (1:Nat)≠0),if_neg (by decide : (1:Nat)≠2),if_neg (by decide : (1:Nat)≠3),if_neg (by decide : (2:Nat)≠0),if_neg (by decide : (2:Nat)≠1),if_neg (by decide : (2:Nat)≠3),if_neg (by decide : (3:Nat)≠0),if_neg (by decide : (3:Nat)≠1),if_neg (by decide : (3:Nat)≠2),K0,K1,K2,K3] at E ⊢ <;> grind
 have Jzero (k:Nat)(hk:k<4):J k=0:=by
   have H:=dense_left_cancel (List.range 4) (B e u i) (C e u i) (e.f DB) J List.nodup_range
     (by intro a ha b hb;have H:=small_left e u i hu hi a b (List.mem_range.mp ha) (List.mem_range.mp hb);unfold dot δ at H;by_cases h:a=b <;> simp [h] at H ⊢ <;> grind)
     (fun a ha=>BJ a ha) k (List.mem_range.mpr hk)
   exact D6DirectNormalizedReferenceField.integer_scale_cancel e DB DB_nonzero _ H
 have H:=Rel r (List.mem_range.mpr hr)
 have H0:=Jzero 0 (by decide)
 have H1:=Jzero 1 (by decide)
 have H2:=Jzero 2 (by decide)
 have H3:=Jzero 3 (by decide)
 change dot (List.range 21) (v e u i) Z=0 at H0
 change dot (List.range 21) (w e u i) Z=0 at H1
 change dot (List.range 21) (x e u i) Z=0 at H2
 change dot (List.range 21) (y e u i) Z=0 at H3
 rw [H0,H1,H2,H3] at H
 have Q:d0 e*Z r=0:=by grind
 exact D6DirectNormalizedReferenceField.integer_scale_cancel e D6Direct524IntegralPivotData.D (by decide) _ Q
theorem source_kernel_cancel (e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(Z:Nat→L)
 (hAv:∀r:Nat,r<21→sumR ((List.range 21).map (fun k=>eval6 u i (map6 e (D6Direct542Source.sourceRow r k))*Z k))=0)
 (r:Nat)(hr:r<21):Z r=0:=by
 apply actual_new_cancel e u i hu hi Z _ r hr
 intro r hr
 have E:dot (List.range 21) (newA e u i r) Z=
    sumR ((List.range 21).map (fun k=>eval6 u i (map6 e (D6Direct542Source.sourceRow r k))*Z k)):=by
   unfold dot; apply sumR_congr
   intro j hj
   unfold newA D6Short542Anchor.ev
   rw [D6Direct542SourceAll.rowAt_source r j (List.mem_range.mp hr) (by have H:=List.mem_range.mp hj;omega)]
 rw [E];exact hAv r (List.mem_range.mp hr)
#print axioms actual_new_cancel
#print axioms source_kernel_cancel
end D6Short542Cancel
