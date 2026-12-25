import D6Direct568Physical
import D6Direct568OriginalDense
import D6RankTwo537
import D6DirectNormalizedReferenceField
namespace D6Direct568NormalizedReference
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore D6Direct568IntegralPivotData
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
def physical (e:Emb Int K)(u i:K)(k j:Nat):K:=D6Direct568Physical.physical e u i k (swapC j)
def sourceRowL (r j:Nat):Six Int:=D6Direct568Source.sourceRow r (swapC j)
theorem actual_physical_kernel (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r k:Nat)(hr:r<15)(hk:k<24):
 sumR ((List.range 39).map (fun j=>eval6 u i (map6 e (sourceRowL r j))*physical e u i k j))=0:=by
 let f:=fun j=>eval6 u i (map6 e (D6Direct568Source.sourceRow r j))*D6Direct568Physical.physical e u i k j
 have E:sumR ((List.range 39).map (fun j=>eval6 u i (map6 e (sourceRowL r j))*physical e u i k j))=sumR (((List.range 39).map swapC).map f):=by rw [List.map_map];rfl
 rw [E,D6RankTwo537.sum_perm swap_range f]
 exact D6Direct568Physical.actual_physical_kernel e u i hu hi r k hr hk
theorem physical_free_eval (e:Emb Int K)(u i:K)(j k:Nat)(hj:j<24)(hk:k<24):
 physical e u i k (15+j)=if j=k then e.f (D6Direct568Data.lc[k]?.getD 0) else 0:=by
 have E:swapC (15+j)=D6Direct568Free.freeIndex j:=by unfold swapC D6Direct568Free.freeIndex;split <;> (try split) <;> (try split) <;> omega
 unfold physical;rw [E]
 exact D6Direct568Physical.physical_free_eval e u i j k hj hk
theorem compare_physical_normalized (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<15→sumR ((List.range 39).map (fun j=>eval6 u i (map6 e (sourceRowL r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (15+j)=if j=k then 1 else 0)
 (j:Nat)(hj:j<39):
 e.f D6Direct568IntegralPivotData.D * (physical e u i k j-e.f (D6Direct568Data.lc[k]?.getD 0)*v j)=0:=by
 let c:=e.f (D6Direct568Data.lc[k]?.getD 0)
 let x:=physical e u i k
 let y:=fun j=>c*v j
 have hx:∀r:Nat,r<15→sumR ((List.range 39).map (fun j=>eval6 u i (map6 e (sourceRowL r j))*x j))=0:=by
   intro r hr;exact actual_physical_kernel e u i hu hi r k hr hk
 have hy:∀r:Nat,r<15→sumR ((List.range 39).map (fun j=>eval6 u i (map6 e (sourceRowL r j))*y j))=0:=by
   intro r hr
   have E:sumR ((List.range 39).map (fun j=>eval6 u i (map6 e (sourceRowL r j))*y j))=
      c*sumR ((List.range 39).map (fun j=>eval6 u i (map6 e (sourceRowL r j))*v j)):=by
     rw [←sumR_mul_left]
     apply sumR_congr
     intro j hj
     unfold y
     grind
   rw [E,hv r hr];grind
 have hf:∀j:Nat,15≤j→j<39→x j=y j:=by
   intro j hj htop
   let s:=j-15
   have hb:s<24:=by dsimp [s];omega
   have hh:j=15+s:=by dsimp [s];omega
   rw [hh]
   unfold x y
   rw [physical_free_eval e u i s k hb hk,hfree s hb]
   by_cases H:s=k <;> simp [H,c] <;> grind
 change e.f D6Direct568IntegralPivotData.D*(x j-y j)=0
 by_cases h:j<15
 · have Hprefix:∀r:Nat,r<15→sumR ((List.range 15).map (fun k=>eval6 u i (map6 e (sourceRowL r k))*(x k-y k)))=0:=by
     intro r hr
     exact prefix_difference_zero 15 24 (fun j=>eval6 u i (map6 e (sourceRowL r j))) x y (hx r hr) (hy r hr) hf
   exact D6Direct568OriginalDense.source_kernel_cancel e u i hu hi (fun j=>x j-y j) Hprefix j h
 · rw [hf j (by omega) hj];grind
theorem normalized_reference_exact (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<15→sumR ((List.range 39).map (fun j=>eval6 u i (map6 e (sourceRowL r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (15+j)=if j=k then 1 else 0)
 (hcancel:∀z:K,e.f D6Direct568IntegralPivotData.D*z=0→z=0)(j:Nat)(hj:j<39):
 physical e u i k j=e.f (D6Direct568Data.lc[k]?.getD 0)*v j:=by
 have H:=hcancel _ (compare_physical_normalized e u i hu hi k hk v hv hfree j hj)
 grind
#print axioms physical_free_eval
#print axioms actual_physical_kernel
#print axioms compare_physical_normalized
#print axioms normalized_reference_exact
end D6Direct568NormalizedReference
