import D6Direct536NormalizedReference
import D6DirectNormalizedReferenceField
namespace D6Direct536FieldReference
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum D6DirectNormalizedReferenceField
variable {K:Type}[Lean.Grind.Field K]
theorem normalized_reference536_field (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<27→sumR ((List.range 51).map (fun j=>eval6 u i (map6 e (D6Direct536Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (27+j)=if j=k then 1 else 0)(j:Nat)(hj:j<51):
 D6Direct536NormalizedReference.physical e u i k j=e.f (D6Direct536Data.lc[k]?.getD 0)*v j:=by
 apply D6Direct536NormalizedReference.normalized_reference_exact e u i hu hi k hk v hv hfree _ j hj
 exact integer_scale_cancel e _ (by decide)
#print axioms normalized_reference536_field
end D6Direct536FieldReference