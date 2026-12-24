import D6Direct524NormalizedReference
import D6Direct525NormalizedReference
import D6Direct526NormalizedReference
namespace D6DirectNormalizedReferenceField
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum
variable {K:Type}[Lean.Grind.Field K]
theorem integer_scale_cancel (e:Emb Int K)(D:Int)(hD:D≠0)(z:K)(hz:e.f D*z=0):z=0:=by
 have h:e.f D≠0:=by
   intro H
   apply hD
   apply e.inject D 0
   rw [H,e.zero]
 have I:=Lean.Grind.Field.mul_inv_cancel h
 calc
   z = z*1 := by grind
   _ = z*(e.f D*(e.f D)⁻¹) := by rw [I]
   _ = (e.f D*z)*(e.f D)⁻¹ := by grind
   _ = 0 := by rw [hz];grind
theorem normalized_reference524_field (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<21→sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct524Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (21+j)=if j=k then 1 else 0)(j:Nat)(hj:j<45):
 D6Direct524NormalizedReference.physical e u i k j=e.f (D6Direct524Data.lc[k]?.getD 0)*v j:=by
 apply D6Direct524NormalizedReference.normalized_reference_exact e u i hu hi k hk v hv hfree _ j hj
 exact integer_scale_cancel e _ (by decide)
#print axioms normalized_reference524_field
theorem normalized_reference525_field (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<21→sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct525Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (21+j)=if j=k then 1 else 0)(j:Nat)(hj:j<45):
 D6Direct525NormalizedReference.physical e u i k j=e.f (D6Direct525Data.lc[k]?.getD 0)*v j:=by
 apply D6Direct525NormalizedReference.normalized_reference_exact e u i hu hi k hk v hv hfree _ j hj
 exact integer_scale_cancel e _ (by decide)
#print axioms normalized_reference525_field
theorem normalized_reference526_field (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(k:Nat)(hk:k<24)(v:Nat→K)
 (hv:∀r:Nat,r<21→sumR ((List.range 45).map (fun j=>eval6 u i (map6 e (D6Direct526Source.sourceRow r j))*v j))=0)
 (hfree:∀j:Nat,j<24→v (21+j)=if j=k then 1 else 0)(j:Nat)(hj:j<45):
 D6Direct526NormalizedReference.physical e u i k j=e.f (D6Direct526Data.lc[k]?.getD 0)*v j:=by
 apply D6Direct526NormalizedReference.normalized_reference_exact e u i hu hi k hk v hv hfree _ j hj
 exact integer_scale_cancel e _ (by decide)
#print axioms normalized_reference526_field
#print axioms integer_scale_cancel
end D6DirectNormalizedReferenceField