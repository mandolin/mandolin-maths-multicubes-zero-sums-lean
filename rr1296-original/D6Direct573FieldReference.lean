import D6Direct573NormalizedReference
import D6DirectNormalizedReferenceField
namespace D6Direct573FieldReference
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum D6DirectNormalizedReferenceField D6Direct573IntegralPivotData
variable {K:Type}[Lean.Grind.Field K]
theorem normalized_reference573_field (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀ r:Nat,r<18→sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (D6Direct573Source.sourceRow r j))*v j))=0)
 (hfree:∀ j:Nat,j<24→v (D6Direct573Free.freeIndex j)=if j=k then 1 else 0)(j:Nat)(hj:j<42):
 D6Direct573Physical.physical e u i k j=e.f (D6Direct573Data.lc[k]?.getD 0)*v j:=by
 let w:=fun t=>v (swapC t)
 have hV:∀ r:Nat,r<18→sumR ((List.range 42).map (fun t=>eval6 u i (map6 e (D6Direct573NormalizedReference.sourceRowL r t))*w t))=0:=by
   intro r hr
   let f:=fun t=>eval6 u i (map6 e (D6Direct573Source.sourceRow r t))*v t
   have E:sumR ((List.range 42).map (fun t=>eval6 u i (map6 e (D6Direct573NormalizedReference.sourceRowL r t))*w t))=sumR (((List.range 42).map swapC).map f):=by rw [List.map_map];rfl
   rw [E,D6RankTwo537.sum_perm swap_range f]
   exact hv r hr
 have hF:∀ t:Nat,t<24→w (18+t)=if t=k then 1 else 0:=by
   intro t ht
   have E:swapC (18+t)=D6Direct573Free.freeIndex t:=by unfold swapC D6Direct573Free.freeIndex;split <;> (try split) <;> (try split) <;> omega
   unfold w;rw [E];exact hfree t ht
 have H:=D6Direct573NormalizedReference.normalized_reference_exact e u i hu hi k hk w hV hF (integer_scale_cancel e _ (by decide)) (unswapC j) (unswap_lt j hj)
 unfold D6Direct573NormalizedReference.physical w at H
 rw [swap_invol] at H
 exact H
#print axioms normalized_reference573_field
end D6Direct573FieldReference
