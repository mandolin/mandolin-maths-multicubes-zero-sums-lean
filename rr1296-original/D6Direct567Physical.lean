import D6DirectOriginalNormalizationCore
import D6Direct567SourceAll
import D6Direct567Free
namespace D6Direct567Physical
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
def physical (e:Emb Int K)(u i:K)(k j:Nat):K:=
 e.f (D6Direct567Data.weightAt j)*eval6 u i (map6 e (D6Direct567Data.colAt j k))
theorem physical_free_eval (e:Emb Int K)(u i:K)(j k:Nat)(hj:j<24)(hk:k<24):
 physical e u i k (D6Direct567Free.freeIndex j)=if j=k then e.f (D6Direct567Data.lc[k]?.getD 0) else 0:=by
 have h:=congrArg (fun z=>eval6 u i (map6 e z)) (D6Direct567Free.free_block j k hj hk)
 rw [map6_scale,eval6_scale] at h
 change physical e u i k (D6Direct567Free.freeIndex j)=_ at h
 by_cases H:j=k
 · rw [if_pos H] at h ⊢
   have S:eval6 u i (map6 e (D6Direct567Free.scalar6 (D6Direct567Data.lc[k]?.getD 0)))=e.f (D6Direct567Data.lc[k]?.getD 0):=by
     simp [D6Direct567Free.scalar6,map6,map3,eval6,eval3,zero3,e.zero];grind
   rw [S] at h
   exact h
 · rw [if_neg H,map6_zero,eval6_zero] at h
   simpa only [if_neg H] using h
theorem actual_physical_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<12)(hk:k<24):
 sumR ((List.range 36).map (fun j=>eval6 u i (map6 e (D6Direct567Source.sourceRow r j))*physical e u i k j))=0:=by
 have H:=D6Direct567SourceAll.actual_dense_kernel e u i hu hi r k hr hk
 have E:sumR ((List.range 36).map (fun j=>eval6 u i (map6 e (D6Direct567Source.sourceRow r j))*physical e u i k j)) =
   sumR ((List.range 36).map (fun j=>eval6 u i (map6 e (D6Direct567Source.sourceRow r j))*e.f (D6Direct567Data.weightAt j)*eval6 u i (map6 e (D6Direct567Data.colAt j k)))):=by
   apply sumR_congr
   intro j hj
   unfold physical
   grind
 rw [E];exact H
#print axioms physical_free_eval
#print axioms actual_physical_kernel
end D6Direct567Physical
