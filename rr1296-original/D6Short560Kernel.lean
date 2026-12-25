import D6Short560All
import D6Direct558NormalizedReference
import D6Direct560Free
import D6Direct560LCMAll
import D6DirectOriginalNormalizationCore
namespace D6Short560Kernel
open D6Short560Anchor D6Short560Coeff D6Short560All D6RankTwoCore D6RankListShortCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
theorem old_kernel {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<27)(hk:k<24):
 dot (List.range 51) (oldA e u i r) (physical0 e u i k)=0:=by
 have H:=D6Direct558NormalizedReference.actual_physical_kernel e u i hu hi (D6Direct560Source.perm r) k (D6Direct560Source.perm_lt r hr) hk
 unfold dot
 have E:sumR ((List.range 51).map (fun j=>oldA e u i r j*physical0 e u i k j))=
    sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct558NormalizedReference.sourceRowL (D6Direct560Source.perm r) j))*D6Direct558NormalizedReference.physical e u i k j)):=by
   apply sumR_congr
   intro j hj
   unfold oldA D6Short560Anchor.ev D6Direct558NormalizedReference.sourceRowL D6Direct558NormalizedReference.physical D6Direct558Physical.physical physical0
   rw [D6Direct558IntegralPivotData.A_eq _ _ (D6Direct560Source.perm_lt r hr),D6Direct558OriginalDense.rowAt_source _ _ (D6Direct560Source.perm_lt r hr) (D6Direct558IntegralPivotData.swap_lt j (List.mem_range.mp hj))]
   rfl
 rw [E];exact H
theorem dot_pad (f:Nat→K)(e:Emb Int K)(u i:K)(p:Nat):
 dot (List.range 51) f (pad e u i p)=dot (List.range 27) f (fun j=>oldC e u i j p):=by
 unfold dot
 have H:=sumR_range_trim 27 24 (fun j=>f j*pad e u i p j) (by
   intro j hj ht
   unfold pad
   simp [show ¬j<27 by omega]
   grind)
 change sumR ((List.range 51).map (fun j=>f j*pad e u i p j))=_ at H
 rw [H]
 apply sumR_congr
 intro j hj
 unfold pad
 rw [if_pos (List.mem_range.mp hj)]
theorem ev_subA (e:Emb Int K)(u i:K)(a b:Six Int):D6Short560Anchor.ev e u i (D6RankTwo538Det.sub6I a b)=D6Short560Anchor.ev e u i a-D6Short560Anchor.ev e u i b:=D6RankTwo538Det.ev_sub e u i a b
theorem ev_mulA (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(a b:Six Int):D6Short560Anchor.ev e u i (mul6 a b)=D6Short560Anchor.ev e u i a*D6Short560Anchor.ev e u i b:=D6RankTwo538Det.ev_mul e u i hu hi a b
theorem eval_cross (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k j:Nat)(hk:k<24)(hj:j<51):
 (d0 e u i*e.f (bI k))*physical1 e u i k j=
 (d0 e u i*e.f (aI k))*physical0 e u i k j-
 (e.f (bI k)*dot (List.range 51) (V e u i 9) (physical1 e u i k))*pad e u i 9 j-
 (e.f (bI k)*dot (List.range 51) (V e u i 10) (physical1 e u i k))*pad e u i 10 j:=by
 have H:=congrArg (D6Short560Anchor.ev e u i) (cross_all k j hk hj)
 simp only [shortL,shortR,ev_scale,ev_subA,ev_mulA e u i hu hi,ev_t0,ev_t1,ev_pad e u i hu hi 9 _ (by decide),ev_pad e u i hu hi 10 _ (by decide)] at H
 rw [←j0_all k hk,←j1_all k hk,ev_j0 e u i hu hi,ev_j1 e u i hu hi,e.mul,e.mul,ev_dI e u i] at H
 grind
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem oldLC_nonzero (k:Fin 24):bI k.val≠0:=by revert k;decide +kernel
theorem old_scale_cancel {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(z:L)
 (hz:(d0 e u i*e.f (bI k))*z=0):z=0:=by
 have H:d0 e u i*(e.f (bI k)*z)=0:=by grind
 rw [←ev_dI e] at H
 have Q:=D6DirectNormalizedReferenceField.integer_scale_cancel e dI (by decide) _ H
 exact D6DirectNormalizedReferenceField.integer_scale_cancel e (bI k) (oldLC_nonzero ⟨k,hk⟩) z Q
theorem actual_kernel {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(k r:Nat)(hk:k<24)(hr:r<27):
 dot (List.range 51) (newA e u i r) (physical1 e u i k)=0:=by
 have hp:∀p∈S,dot (List.range 51) (oldA e u i r) (fun j=>pad e u i p j)=d0 e u i*δ r p:=by
   intro p hp
   have H:p=9∨p=10:=by simpa [S] using hp
   rw [dot_pad]
   exact old_right e u i hu hi r p (List.mem_range.mpr hr) (by rcases H with H|H <;> rw [H] <;> decide)
 have HC:∀j∈List.range 51,(d0 e u i*e.f (bI k))*physical1 e u i k j=
    (d0 e u i*e.f (aI k))*physical0 e u i k j-
     sumR (S.map (fun p=>(e.f (bI k)*dot (List.range 51) (V e u i p) (physical1 e u i k))*pad e u i p j)):=by
   intro j hj
   have H:=eval_cross e u i hu hi k j hk (List.mem_range.mp hj)
   simp only [S,List.map_cons,List.map_nil,sumR];grind
 have H:=kernel_of_list_short (List.range 51) S (oldA e u i) (V e u i) (physical0 e u i k) (physical1 e u i k)
   (fun j p=>pad e u i p j) r (d0 e u i) (e.f (aI k)) (e.f (bI k)) (old_kernel e u i hu hi r k hr hk) hp HC (old_scale_cancel e u i hu hi k hk)
 rw [←H]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact actual_update e u i r j hr (List.mem_range.mp hj)
 · intro j hj;rfl
theorem actual_source_kernel {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(k r:Nat)(hk:k<24)(hr:r<27):
 sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct560Source.sourceRow r (D6Direct558IntegralPivotData.swapC j)))*physical1 e u i k j))=0:=by
 have H:=actual_kernel e u i hu hi k r hk hr
 have E:dot (List.range 51) (newA e u i r) (physical1 e u i k)=
    sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct560Source.sourceRow r (D6Direct558IntegralPivotData.swapC j)))*physical1 e u i k j)):=by
   unfold dot
   apply sumR_congr
   intro j hj
   unfold newA D6Short560Anchor.ev
   rw [D6Direct560Source.rowAt_source r (D6Direct558IntegralPivotData.swapC j) hr (D6Direct558IntegralPivotData.swap_lt j (List.mem_range.mp hj))]
 rw [E] at H;exact H
theorem physical_free_eval (e:Emb Int K)(u i:K)(j k:Nat)(hj:j<24)(hk:k<24):
 physical1 e u i k (27+j)=if j=k then e.f (aI k) else 0:=by
 have h:=congrArg (D6Short560Anchor.ev e u i) (D6Direct560Free.free_block j k hj hk)
 rw [ev_scale] at h
 have E:D6Direct558IntegralPivotData.swapC (27+j)=D6Direct560Free.freeIndex j:=by unfold D6Direct558IntegralPivotData.swapC D6Direct560Free.freeIndex;split <;> (try split) <;> (try split) <;> omega
 unfold physical1
 rw [E]
 change e.f (D6Direct560Data.weightAt (D6Direct560Free.freeIndex j))*D6Short560Anchor.ev e u i (D6Direct560Data.colAt (D6Direct560Free.freeIndex j) k)=_ at h
 by_cases H:j=k
 · rw [if_pos H] at h ⊢
   have S:D6Short560Anchor.ev e u i (D6Direct560Free.scalar6 (D6Direct560Data.lc[k]?.getD 0))=e.f (aI k):=by
     simp [D6Short560Anchor.ev,D6Direct560Free.scalar6,map6,map3,eval6,eval3,zero3,e.zero,aI];grind
   rw [S] at h;exact h
 · rw [if_neg H] at h
   have S:D6Short560Anchor.ev e u i (zero6:Six Int)=0:=D6RankTwo538Det.ev_zero e u i
   rw [S] at h
   simpa only [if_neg H] using h
#print axioms old_kernel
#print axioms eval_cross
#print axioms old_scale_cancel
#print axioms actual_kernel
#print axioms actual_source_kernel
#print axioms physical_free_eval
end D6Short560Kernel

