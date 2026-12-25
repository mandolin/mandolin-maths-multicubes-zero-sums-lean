import D6Short560Kernel
import D6Short560Cancel
namespace D6Short560Normalized
open D6Short560Kernel D6Short560Coeff D6Short560Cancel D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation D6DirectOriginalNormalizationCore
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {L:Type}[Lean.Grind.Field L]
theorem normalized_reference560_logical (e:Emb Int L)(u i:L)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→L)
 (hv:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct560Source.sourceRow r (D6Direct558IntegralPivotData.swapC j)))*v j))=0)
 (hfree:∀j:Nat,j<24→v (27+j)=if j=k then 1 else 0)(j:Nat)(hj:j<51):
 physical1 e u i k j=e.f (aI k)*v j:=by
 let a:=e.f (aI k)
 let x:=physical1 e u i k
 let y:=fun j=>a*v j
 have hx:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct560Source.sourceRow r (D6Direct558IntegralPivotData.swapC j)))*x j))=0:=by
   intro r hr;exact actual_source_kernel e u i hu hi k r hk hr
 have hy:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct560Source.sourceRow r (D6Direct558IntegralPivotData.swapC j)))*y j))=0:=by
   intro r hr
   have E:sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct560Source.sourceRow r (D6Direct558IntegralPivotData.swapC j)))*y j))=
      a*sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct560Source.sourceRow r (D6Direct558IntegralPivotData.swapC j)))*v j)):=by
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
   by_cases H:s=k <;> simp [H,a] <;> grind
 change x j=y j
 by_cases h:j<27
 · have Hprefix:∀r:Nat,r<27→sumR ((List.range 27).map (fun k=>eval6 u i (map6 e (D6Direct560Source.sourceRow r (D6Direct558IntegralPivotData.swapC k)))*(x k-y k)))=0:=by
     intro r hr
     exact prefix_difference_zero 27 24 (fun j=>eval6 u i (map6 e (D6Direct560Source.sourceRow r (D6Direct558IntegralPivotData.swapC j)))) x y (hx r hr) (hy r hr) hf
   have H:=source_kernel_cancel e u i hu hi (fun j=>x j-y j) Hprefix j h
   grind
 · exact hf j (by omega) hj
#print axioms normalized_reference560_logical
end D6Short560Normalized
