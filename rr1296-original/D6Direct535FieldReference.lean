import D6Direct535NormalizedReference
import D6DirectNormalizedReferenceField
namespace D6Direct535FieldReference
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum D6DirectNormalizedReferenceField
variable {K:Type}[Lean.Grind.Field K]
theorem normalized_reference535_field (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<24→sumR ((List.range 48).map (fun j=>eval6 u i (map6 e (D6Direct535Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (24+j)=if j=k then 1 else 0)(j:Nat)(hj:j<48):
 D6Direct535NormalizedReference.physical e u i k j=e.f (D6Direct535Data.lc[k]?.getD 0)*v j:=by
 apply D6Direct535NormalizedReference.normalized_reference_exact e u i hu hi k hk v hv hfree _ j hj
 exact integer_scale_cancel e _ (by decide)
#print axioms normalized_reference535_field
end D6Direct535FieldReference