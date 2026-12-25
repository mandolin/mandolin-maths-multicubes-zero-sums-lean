import D6Short549All
import D6Direct549Free
import D6Direct549LCMAll
import D6DirectOriginalNormalizationCore
namespace D6Short549Kernel
open D6Short549Anchor D6Short549Coeff D6Short549All D6RankTwoCore D6RankFourCore D6RankFourShortCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
theorem oldA_source (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<21)(hc:c<45):
 oldA e u i r c=eval6 u i (map6 e (D6Direct531Source.sourceRow (D6Direct549Source.perm r) c)):=by
 unfold oldA D6Short549Anchor.ev
 rw [D6Direct531IntegralPivotData.A_eq _ _ (D6Direct549Source.perm_lt r hr),D6Direct531OriginalDense.rowAt_source _ _ (D6Direct549Source.perm_lt r hr) hc]
theorem old_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<21)(hk:k<24):
 dot (List.range 45) (oldA e u i r) (physical0 e u i k)=0:=by
 have H:=D6Direct531OriginalDense.actual_dense_kernel e u i hu hi (D6Direct549Source.perm r) k (D6Direct549Source.perm_lt r hr) hk
 unfold dot
 have E:sumR ((List.range 45).map (fun j=>oldA e u i r j*physical0 e u i k j))=
   sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct531Source.sourceRow (D6Direct549Source.perm r) j))*e.f (D6Direct531Data.weightAt j)*eval6 u i (map6 e (D6Direct531Data.colAt j k)))):=by
   apply sumR_congr
   intro j hj
   rw [oldA_source e u i r j hr (List.mem_range.mp hj)]
   unfold physical0 D6Short549Anchor.ev
   grind
 rw [E];exact H
theorem dot_pad (f:Nat→K)(e:Emb Int K)(u i:K)(c:Nat):
 dot (List.range 45) f (pad e u i c)=dot (List.range 21) f (fun j=>oldC e u i j c):=by
 unfold dot
 have H:=sumR_range_trim 21 24 (fun j=>f j*pad e u i c j) (by
   intro j hj ht
   unfold pad
   simp [show ¬j<21 by omega]
   grind)
 change sumR ((List.range 45).map (fun j=>f j*pad e u i c j))=_ at H
 rw [H]
 apply sumR_congr
 intro j hj
 unfold pad
 rw [if_pos (List.mem_range.mp hj)]
theorem ev_subA (e:Emb Int K)(u i:K)(a b:Six Int):D6Short549Anchor.ev e u i (D6RankTwo538Det.sub6I a b)=D6Short549Anchor.ev e u i a-D6Short549Anchor.ev e u i b:=D6RankTwo538Det.ev_sub e u i a b
theorem ev_mulA (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(a b:Six Int):D6Short549Anchor.ev e u i (mul6 a b)=D6Short549Anchor.ev e u i a*D6Short549Anchor.ev e u i b:=D6RankTwo538Det.ev_mul e u i hu hi a b
theorem eval_cross (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k j:Nat)(hk:k<24)(hj:j<45):
 (d0 e*e.f (bI k))*physical1 e u i k j=
 (d0 e*e.f (aI k))*physical0 e u i k j-
 (e.f (bI k)*dot (List.range 45) (v e u i) (physical1 e u i k))*pad e u i 17 j-
 (e.f (bI k)*dot (List.range 45) (w e u i) (physical1 e u i k))*pad e u i 18 j-
 (e.f (bI k)*dot (List.range 45) (x e u i) (physical1 e u i k))*pad e u i 19 j-
 (e.f (bI k)*dot (List.range 45) (y e u i) (physical1 e u i k))*pad e u i 20 j:=by
 have H:=congrArg (D6Short549Anchor.ev e u i) (cross_all k j hk hj)
 simp only [shortL,shortR,ev_scale,ev_subA,ev_mulA e u i hu hi,ev_t0,ev_t1,ev_pad] at H
 rw [←j0_all k hk,←j1_all k hk,←j2_all k hk,←j3_all k hk,
     ev_j0 e u i hu hi,ev_j1 e u i hu hi,ev_j2 e u i hu hi,ev_j3 e u i hu hi,e.mul,e.mul] at H
 unfold dI at H
 unfold d0
 grind
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem oldLC_nonzero (k:Fin 24):bI k.val≠0:=by revert k;decide +kernel
theorem old_scale_cancel {L:Type}[Lean.Grind.Field L](e:Emb Int L)(k:Nat)(hk:k<24)(z:L)
 (hz:(d0 e*e.f (bI k))*z=0):z=0:=by
 unfold d0 at hz
 have H:e.f D6Direct531IntegralPivotData.D*(e.f (bI k)*z)=0:=by grind
 have Q:=D6DirectNormalizedReferenceField.integer_scale_cancel e D6Direct531IntegralPivotData.D (by decide) _ H
 exact D6DirectNormalizedReferenceField.integer_scale_cancel e (bI k) (oldLC_nonzero ⟨k,hk⟩) z Q
theorem actual_kernel {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(k r:Nat)(hk:k<24)(hr:r<21):
 dot (List.range 45) (newA e u i r) (physical1 e u i k)=0:=by
 have hp:dot (List.range 45) (oldA e u i r) (pad e u i 17)=d0 e*δ r 17:=by rw [dot_pad];exact old_right e u i hu hi r 17 (List.mem_range.mpr hr) (by decide)
 have hq:dot (List.range 45) (oldA e u i r) (pad e u i 18)=d0 e*δ r 18:=by rw [dot_pad];exact old_right e u i hu hi r 18 (List.mem_range.mpr hr) (by decide)
 have hs:dot (List.range 45) (oldA e u i r) (pad e u i 19)=d0 e*δ r 19:=by rw [dot_pad];exact old_right e u i hu hi r 19 (List.mem_range.mpr hr) (by decide)
 have ht:dot (List.range 45) (oldA e u i r) (pad e u i 20)=d0 e*δ r 20:=by rw [dot_pad];exact old_right e u i hu hi r 20 (List.mem_range.mpr hr) (by decide)
 have H:=kernel_of_four_short (List.range 45) (oldA e u i) (physical0 e u i k) (physical1 e u i k) (pad e u i 17) (pad e u i 18) (pad e u i 19) (pad e u i 20) (v e u i) (w e u i) (x e u i) (y e u i) 17 18 19 20 r (d0 e) (e.f (aI k)) (e.f (bI k)) (old_kernel e u i hu hi r k hr hk) hp hq hs ht
   (fun j hj=>eval_cross e u i hu hi k j hk (List.mem_range.mp hj))
   (old_scale_cancel e k hk)
 rw [←H]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact actual_update e u i r j hr
 · intro j hj;rfl
theorem actual_source_kernel {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(k r:Nat)(hk:k<24)(hr:r<21):
 sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct549Source.sourceRow r j))*physical1 e u i k j))=0:=by
 have H:=actual_kernel e u i hu hi k r hk hr
 have E:dot (List.range 45) (newA e u i r) (physical1 e u i k)=
    sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct549Source.sourceRow r j))*physical1 e u i k j)):=by
   unfold dot
   apply sumR_congr
   intro j hj
   unfold newA D6Short549Anchor.ev
   rw [D6Direct549SourceAll.rowAt_source r j hr (List.mem_range.mp hj)]
 rw [E] at H
 exact H
theorem physical_free_eval (e:Emb Int K)(u i:K)(j k:Nat)(hj:j<24)(hk:k<24):
 physical1 e u i k (21+j)=if j=k then e.f (aI k) else 0:=by
 have h:=congrArg (D6Short549Anchor.ev e u i) (D6Direct549Free.free_block j k hj hk)
 rw [ev_scale] at h
 change physical1 e u i k (21+j)=_ at h
 by_cases H:j=k
 · rw [if_pos H] at h ⊢
   have S:D6Short549Anchor.ev e u i (D6Direct549Free.scalar6 (D6Direct549Data.lc[k]?.getD 0))=e.f (aI k):=by
     simp [D6Short549Anchor.ev,D6Direct549Free.scalar6,map6,map3,eval6,eval3,zero3,e.zero,aI];grind
   rw [S] at h;exact h
 · rw [if_neg H] at h
   have S:D6Short549Anchor.ev e u i (zero6:Six Int)=0:=D6RankTwo538Det.ev_zero e u i
   rw [S] at h
   simpa only [if_neg H] using h
#print axioms old_kernel
#print axioms eval_cross
#print axioms old_scale_cancel
#print axioms actual_kernel
#print axioms actual_source_kernel
#print axioms physical_free_eval
end D6Short549Kernel
