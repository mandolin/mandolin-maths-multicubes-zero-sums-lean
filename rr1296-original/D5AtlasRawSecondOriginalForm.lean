import D5RaySecondSelectedOutside
import D5RaySecondDiscriminant
namespace D5AtlasRawSecondOriginalForm
open D5RaySelectionInterface D5RayNormLattice D5RaySecondSelectedOutside D5RayMove
def origA (Q:Fin 5→ℤ):ℤ:=sd2 Q*A2 Q
def origB (Q:Fin 5→ℤ):ℤ:=B2 Q
def origC (Q:Fin 5→ℤ):ℤ:=(Q 1+Q 4)*(Q 4+Q 3)

theorem exact_substitution (Q:Fin 5→ℤ)(a k:ℤ):
    G (origA Q) (origB Q) (origC Q) a (sd2 Q*k)
      =sd2 Q*G (A2 Q) (B2 Q) (C2 Q) a k:=by
  simp [G,origA,origB,origC,A2,B2,C2,sd2];ring
theorem exact_discriminant (Q:Fin 5→ℤ):
    origB Q^2-4*origA Q*origC Q=B2 Q^2-4*A2 Q*C2 Q:=by
  simp [origA,origB,origC,A2,B2,C2,sd2];ring
theorem exact_V (Q:Fin 5→ℤ)(a k:ℤ):
    G (origA Q) (origB Q) (origC Q) a (sd2 Q*k)=
      sd2 Q*(secondW Q a k 1+secondW Q a k 3):=by rw [exact_substitution,second_actual_form]
/-- Full original b2 divisor retained automatically for every
    integer k. Any additional p^e divisor of k multiplies this
    precision exactly in the product, no division needed. -/
theorem full_B_precision (B k M:ℤ)(h:M∣k):B*M∣B*k:=by
  obtain ⟨t,rfl⟩:=h
  exact ⟨t,by ring⟩
theorem full_axis_precision (B k M:ℤ)(h:M∣k):M∣B*k:=dvd_mul_of_dvd_right h B
#print axioms exact_substitution
#print axioms exact_discriminant
#print axioms exact_V
#print axioms full_B_precision
end D5AtlasRawSecondOriginalForm

