import D6Direct574NormalizedReference
import D6DirectNormalizedReferenceField
namespace D6Direct574FieldReference
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum D6DirectNormalizedReferenceField
variable {K:Type}[Lean.Grind.Field K]
theorem normalized_reference574_field (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<18→sumR ((List.range 42).map (fun j=>eval6 u i (map6 e (D6Direct574Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (18+j)=if j=k then 1 else 0)(j:Nat)(hj:j<42):
 D6Direct574NormalizedReference.physical e u i k j=e.f (D6Direct574Data.lc[k]?.getD 0)*v j:=by
 apply D6Direct574NormalizedReference.normalized_reference_exact e u i hu hi k hk v hv hfree _ j hj
 exact integer_scale_cancel e _ (by decide)
#print axioms normalized_reference574_field
end D6Direct574FieldReference