import D5RayCompositumFiber
import D5RayQuadraticCubicIrred
namespace D5RayActualCompositum
open D5RaySigned D5RayActualGroup D5RayOrbit D5RayCompositumFiber IntermediateField
variable {E Ω:Type*}[Field E][Field Ω][CharZero Ω][Algebra E Ω]
variable (M R:IntermediateField E Ω)[Normal E M][Normal E R]
variable {A:Type*}[CommGroup A]
/-- The ambient field is the actual intermediate-field compositum, not a
postulated group with independently given restriction maps. The
compatibility equations refer to the canonical inclusions of both
subfields into the same compositum. -/
theorem actual_sup_ray_fiber (D:Data E M)(artin:Aut E R≃*A)(r:Aut E R)
    (ht:∀i j:Fin 3,∃g:Aut E M,g (D.tau i)=D.tau j):
    ∃κ:Aut E (M ⊔ R : IntermediateField E Ω), ∃g:Aut E M,
      admissible (encode D g) ∧
      (∀x:M,κ (inclusion le_sup_left x)=inclusion le_sup_left (g x)) ∧
      (∀x:R,κ (inclusion le_sup_right x)=inclusion le_sup_right (r x)) ∧
      ∀i,iterHom g.toRingHom (orbitLen (encode D g) i) (D.rho i)=D.rho i:=by
  letI : Algebra M (M ⊔ R : IntermediateField E Ω):=(inclusion le_sup_left).toAlgebra
  letI : Algebra R (M ⊔ R : IntermediateField E Ω):=(inclusion le_sup_right).toAlgebra
  letI : IsScalarTower E M (M ⊔ R : IntermediateField E Ω):=IsScalarTower.of_algHom (inclusion le_sup_left)
  letI : IsScalarTower E R (M ⊔ R : IntermediateField E Ω):=IsScalarTower.of_algHom (inclusion le_sup_right)
  obtain ⟨κ,HR,HM,HF⟩:=common_normal_ray_fiber (L:=(M ⊔ R : IntermediateField E Ω)) D artin r ht
  refine ⟨κ,AlgEquiv.restrictNormalHom M κ,HM,?_,?_,HF⟩
  · intro x
    exact (AlgEquiv.restrictNormal_commutes κ M x).symm
  · intro x
    have H:=AlgEquiv.restrictNormal_commutes κ R x
    change algebraMap R (M ⊔ R : IntermediateField E Ω) ((AlgEquiv.restrictNormalHom R κ) x)=_ at H
    rw [HR] at H
    exact H.symm
set_option maxHeartbeats 10000000 in
theorem conjugacy_admissible : ∀a b:G,admissible b→admissible (conjugate a b):=by decide
theorem conjugate_actual_admissible (D:Data E M)(a b:Aut E M)(Hb:admissible (encode D b)):
    admissible (encode D (a*b*a⁻¹)):=by
  change admissible (encode D (conjAuto a b))
  rw [encode_conj]
  exact conjugacy_admissible _ _ Hb
#print axioms actual_sup_ray_fiber
#print axioms conjugacy_admissible
#print axioms conjugate_actual_admissible
end D5RayActualCompositum
