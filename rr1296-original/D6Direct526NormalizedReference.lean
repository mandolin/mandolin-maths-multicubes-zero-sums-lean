import D6DirectOriginalNormalizationCore
import D6Direct526OriginalDense
import D6Direct526Free
namespace D6Direct526NormalizedReference
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
def physical (e:Emb Int K)(u i:K)(k j:Nat):K:=
 e.f (D6Direct526Data.weightAt j)*eval6 u i (map6 e (D6Direct526Data.colAt j k))
theorem physical_free_eval (e:Emb Int K)(u i:K)(j k:Nat)(hj:j<24)(hk:k<24):
 physical e u i k (21+j)=if j=k then e.f (D6Direct526Data.lc[k]?.getD 0) else 0:=by
 have h:=congrArg (fun z=>eval6 u i (map6 e z)) (D6Direct526Free.free_block j k hj hk)
 rw [map6_scale,eval6_scale] at h
 change physical e u i k (21+j)=_ at h
 by_cases H:j=k
 · rw [if_pos H] at h ⊢
   have S:eval6 u i (map6 e (D6Direct526Free.scalar6 (D6Direct526Data.lc[k]?.getD 0)))=e.f (D6Direct526Data.lc[k]?.getD 0):=by
     simp [D6Direct526Free.scalar6,map6,map3,eval6,eval3,zero3,e.zero];grind
   rw [S] at h
   exact h
 · rw [if_neg H,map6_zero,eval6_zero] at h
   simpa only [if_neg H] using h
theorem actual_physical_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<21)(hk:k<24):
 sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct526Source.sourceRow r j))*physical e u i k j))=0:=by
 have H:=D6Direct526OriginalDense.actual_dense_kernel e u i hu hi r k hr hk
 have E:sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct526Source.sourceRow r j))*physical e u i k j)) =
   sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct526Source.sourceRow r j))*e.f (D6Direct526Data.weightAt j)*eval6 u i (map6 e (D6Direct526Data.colAt j k)))):=by
   apply sumR_congr
   intro j hj
   unfold physical
   grind
 rw [E];exact H
theorem compare_physical_normalized (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<21→sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct526Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (21+j)=if j=k then 1 else 0)
 (j:Nat)(hj:j<45):
 e.f D6Direct526IntegralPivotData.D * (physical e u i k j-e.f (D6Direct526Data.lc[k]?.getD 0)*v j)=0:=by
 let c:=e.f (D6Direct526Data.lc[k]?.getD 0)
 let x:=physical e u i k
 let y:=fun j=>c*v j
 have hx:∀r:Nat,r<21→sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct526Source.sourceRow r j))*x j))=0:=by
   intro r hr;exact actual_physical_kernel e u i hu hi r k hr hk
 have hy:∀r:Nat,r<21→sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct526Source.sourceRow r j))*y j))=0:=by
   intro r hr
   have E:sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct526Source.sourceRow r j))*y j))=
      c*sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct526Source.sourceRow r j))*v j)):=by
     rw [←sumR_mul_left]
     apply sumR_congr
     intro j hj
     unfold y
     grind
   rw [E,hv r hr];grind
 have hf:∀j:Nat,21≤j→j<45→x j=y j:=by
   intro j hj htop
   let s:=j-21
   have hb:s<24:=by dsimp [s];omega
   have hh:j=21+s:=by dsimp [s];omega
   rw [hh]
   unfold x y
   rw [physical_free_eval e u i s k hb hk,hfree s hb]
   by_cases H:s=k <;> simp [H,c] <;> grind
 change e.f D6Direct526IntegralPivotData.D*(x j-y j)=0
 by_cases h:j<21
 · have Hprefix:∀r:Nat,r<21→sumR ((List.range 21).map (fun k=>eval6 u i (map6 e (D6Direct526Source.sourceRow r k))*(x k-y k)))=0:=by
     intro r hr
     exact prefix_difference_zero 21 24 (fun j=>eval6 u i (map6 e (D6Direct526Source.sourceRow r j))) x y (hx r hr) (hy r hr) hf
   exact D6Direct526OriginalDense.source_kernel_cancel e u i hu hi (fun j=>x j-y j) Hprefix j h
 · rw [hf j (by omega) hj];grind
theorem normalized_reference_exact (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<21→sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct526Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (21+j)=if j=k then 1 else 0)
 (hcancel:∀z:K,e.f D6Direct526IntegralPivotData.D*z=0→z=0)(j:Nat)(hj:j<45):
 physical e u i k j=e.f (D6Direct526Data.lc[k]?.getD 0)*v j:=by
 have H:=hcancel _ (compare_physical_normalized e u i hu hi k hk v hv hfree j hj)
 grind
#print axioms physical_free_eval
#print axioms actual_physical_kernel
#print axioms compare_physical_normalized
#print axioms normalized_reference_exact
end D6Direct526NormalizedReference

