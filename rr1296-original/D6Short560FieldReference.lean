import D6Short560Normalized
import D6DirectNormalizedReferenceField
import D6Short560Coeff
namespace D6Short560FieldReference
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum D6DirectNormalizedReferenceField D6Direct558IntegralPivotData
variable {K:Type}[Lean.Grind.Field K]
theorem normalized_reference560_field (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀ r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct560Source.sourceRow r j))*v j))=0)
 (hfree:∀ j:Nat,j<24→v (D6Direct560Free.freeIndex j)=if j=k then 1 else 0)(j:Nat)(hj:j<51):
 e.f (D6Direct560Data.weightAt j)*D6Short560Anchor.ev e u i (D6Direct560Data.colAt j k)=e.f (D6Direct560Data.lc[k]?.getD 0)*v j:=by
 let w:=fun t=>v (swapC t)
 have hV:∀ r:Nat,r<27→sumR ((List.range 51).map (fun t=>eval6 u i (map6 e (D6Direct560Source.sourceRow r (swapC t)))*w t))=0:=by
   intro r hr
   let f:=fun t=>eval6 u i (map6 e (D6Direct560Source.sourceRow r t))*v t
   have E:sumR ((List.range 51).map (fun t=>eval6 u i (map6 e (D6Direct560Source.sourceRow r (swapC t)))*w t))=sumR (((List.range 51).map swapC).map f):=by rw [List.map_map];rfl
   rw [E,D6RankTwo537.sum_perm swap_range f]
   exact hv r hr
 have hF:∀ t:Nat,t<24→w (27+t)=if t=k then 1 else 0:=by
   intro t ht
   have E:swapC (27+t)=D6Direct560Free.freeIndex t:=by unfold swapC D6Direct560Free.freeIndex;split <;> (try split) <;> (try split) <;> omega
   unfold w;rw [E];exact hfree t ht
 have H:=D6Short560Normalized.normalized_reference560_logical e u i hu hi k hk w hV hF (swapC j) (swap_lt j hj)
 unfold D6Short560Coeff.physical1 D6Short560Coeff.aI w at H
 rw [swap_invol] at H
 exact H
#print axioms normalized_reference560_field
end D6Short560FieldReference
