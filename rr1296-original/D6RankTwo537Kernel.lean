import D6RankTwoKernelCore
import D6RankTwo537Normalized
namespace D6RankTwo537Kernel
open D6RankTwoCore D6RankTwoKernelCore D6RankTwo537 D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
def x0 (e:Emb Int K)(u i:K)(k j:Nat):K:=D6Direct536NormalizedReference.physical e u i k j
def pad (e:Emb Int K)(u i:K)(c j:Nat):K:=if j<27 then oldC e u i j c else 0
def newX (e:Emb Int K)(u i:K)(k j:Nat):K:=
 kernelUpdate (List.range 51) (x0 e u i k) (pad e u i 11) (pad e u i 12) (v e u i) (w e u i) (e.f D6Direct536IntegralPivotData.D) j
theorem dot_pad (e:Emb Int K)(u i:K)(f:Nat→K)(c:Nat):
 dot (List.range 51) f (pad e u i c)=dot (List.range 27) f (fun j=>oldC e u i j c):=by
 unfold dot
 have H:=sumR_range_trim 27 24 (fun j=>f j*pad e u i c j) (by
   intro j hj ht
   unfold pad
   simp [show ¬j<27 by omega]
   grind)
 change sumR ((List.range 51).map (fun j=>f j*pad e u i c j))=_ at H
 rw [H]
 apply sumR_congr
 intro j hj
 unfold pad
 rw [if_pos (List.mem_range.mp hj)]
theorem oldA_source (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<27)(hc:c<51):
 oldA e u i r c=eval6 u i (map6 e (D6Direct536Source.sourceRow (perm r) c)):=by
 unfold oldA D6RankTwo537.ev
 rw [D6Direct536IntegralPivotData.A_eq _ _ (perm_lt r hr),D6Direct536SourceAll.rowAt_source _ _ (perm_lt r hr) hc]
theorem old_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<27)(hk:k<24):
 dot (List.range 51) (oldA e u i r) (x0 e u i k)=0:=by
 have H:=D6Direct536NormalizedReference.actual_physical_kernel e u i hu hi (perm r) k (perm_lt r hr) hk
 unfold dot x0
 have E:sumR ((List.range 51).map (fun j=>oldA e u i r j*D6Direct536NormalizedReference.physical e u i k j))=
   sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct536Source.sourceRow (perm r) j))*D6Direct536NormalizedReference.physical e u i k j)):=by
   apply sumR_congr
   intro j hj
   rw [oldA_source e u i r j hr (List.mem_range.mp hj)]
 rw [E,H]
theorem updated_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<27)(hk:k<24):
 dot (List.range 51) (newA e u i r) (newX e u i k)=0:=by
 have hp:=old_right e u i hu hi r 11 (List.mem_range.mpr hr) (by decide)
 have hq:=old_right e u i hu hi r 12 (List.mem_range.mpr hr) (by decide)
 have hf:dot (List.range 51) (oldA e u i r) (pad e u i 11)=e.f D6Direct536IntegralPivotData.D*δ r 11:=by rw [dot_pad];exact hp
 have hg:dot (List.range 51) (oldA e u i r) (pad e u i 12)=e.f D6Direct536IntegralPivotData.D*δ r 12:=by rw [dot_pad];exact hq
 have H:=kernel_update (List.range 51) (oldA e u i) (x0 e u i k) (pad e u i 11) (pad e u i 12) (v e u i) (w e u i) (e.f D6Direct536IntegralPivotData.D) 11 12 r (old_kernel e u i hu hi r k hr hk) hf hg
 unfold newX
 rw [←H]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact actual_update e u i r j hr
 · intro j hj;rfl
theorem updated_free (e:Emb Int K)(u i:K)(k s:Nat)(hk:k<24)(hs:s<24):
 newX e u i k (27+s)=det e u i*(if s=k then e.f (D6Direct536Data.lc[k]?.getD 0) else 0):=by
 have h1:pad e u i 11 (27+s)=0:=by unfold pad;rw [if_neg (by omega)]
 have h2:pad e u i 12 (27+s)=0:=by unfold pad;simp;omega
 unfold newX
 rw [kernel_free _ _ _ _ _ _ _ _ h1 h2,dot_pad,dot_pad,dot_pad,dot_pad]
 change det e u i*x0 e u i k (27+s)=_
 unfold x0
 rw [D6Direct536NormalizedReference.physical_free_eval e u i s k hs hk]
theorem source_updated_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<27)(hk:k<24):
 sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*newX e u i k j))=0:=by
 have H:=updated_kernel e u i hu hi r k hr hk
 have E:dot (List.range 51) (newA e u i r) (newX e u i k)=
    sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*newX e u i k j)):=by
   unfold dot
   apply sumR_congr
   intro j hj
   rw [D6RankTwo537Normalized.newA_source e u i r j hr (List.mem_range.mp hj)]
 rw [E] at H
 exact H
theorem cross_scale537 {L:Type}[Lean.Grind.Field L](e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(k j:Nat)(hk:k<24)(hj:j<51):
 e.f (D6Direct537Data.lc[k]?.getD 0)*newX e u i k j=
 det e u i*e.f (D6Direct536Data.lc[k]?.getD 0)*D6RankTwo537Normalized.physical e u i k j:=by
 let a:=e.f (D6Direct537Data.lc[k]?.getD 0)
 let b:=det e u i*e.f (D6Direct536Data.lc[k]?.getD 0)
 let x:=fun j=>a*newX e u i k j
 let y:=fun j=>b*D6RankTwo537Normalized.physical e u i k j
 have hx:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*x j))=0:=by
   intro r hr
   have E:sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*x j))=
      a*sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*newX e u i k j)):=by
     rw [←sumR_mul_left]
     apply sumR_congr
     intro j hj
     unfold x
     grind
   rw [E,source_updated_kernel e u i hu hi r k hr hk];grind
 have hy:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*y j))=0:=by
   intro r hr
   have E:sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*y j))=
      b*sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))*D6RankTwo537Normalized.physical e u i k j)):=by
     rw [←sumR_mul_left]
     apply sumR_congr
     intro j hj
     unfold y
     grind
   rw [E,D6RankTwo537Normalized.actual_physical_kernel e u i hu hi r k hr hk];grind
 have hf:∀j:Nat,27≤j→j<51→x j=y j:=by
   intro j h1 h2
   let s:=j-27
   have H:s<24:=by dsimp [s];omega
   have E:j=27+s:=by dsimp [s];omega
   rw [E]
   unfold x y
   rw [updated_free e u i k s hk H,D6RankTwo537Normalized.physical_free_eval e u i s k H hk]
   unfold a b
   by_cases h:s=k <;> simp [h] <;> grind
 change x j=y j
 by_cases h:j<27
 · have Hp:∀r:Nat,r<27→sumR ((List.range 27).map (fun k=>eval6 u i (map6 e (D6Direct537Source.sourceRow r k))*(x k-y k)))=0:=by
     intro r hr
     exact prefix_difference_zero 27 24 (fun j=>eval6 u i (map6 e (D6Direct537Source.sourceRow r j))) x y (hx r hr) (hy r hr) hf
   have Hd:=D6RankTwo537Normalized.source_kernel_cancel e u i hu hi (fun j=>x j-y j) Hp j h
   have Hz:=D6RankTwo537Normalized.field_scale_cancel e u i hu hi _ Hd
   grind
 · exact hf j (by omega) hj
#print axioms dot_pad
#print axioms oldA_source
#print axioms old_kernel
#print axioms updated_kernel
#print axioms updated_free
#print axioms source_updated_kernel
#print axioms cross_scale537
end D6RankTwo537Kernel
