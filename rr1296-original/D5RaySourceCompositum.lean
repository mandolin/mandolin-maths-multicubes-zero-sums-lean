import D5RaySourceSplittingField
namespace D5RaySourceCompositum
open D5RaySigned D5RayOrbit D5RayActualGroup D5RayQuadraticCubicIrred D5RayCompositumFiber D5RayActualCompositum D5RaySourceSplittingField IntermediateField
variable {E Ω:Type*}[Field E][CharZero E][Algebra ℚ E][FiniteDimensional ℚ E]
  [Field Ω][CharZero Ω][Algebra E Ω][IsAlgClosed Ω]
variable {A:Type*}[CommGroup A]
noncomputable instance source_finite (c s:E):FiniteDimensional E (M (Ω:=Ω) c s):=
  Polynomial.IsSplittingField.finiteDimensional _ (P c s)
/-- Build the actual common compositum and a single conjugacy class whose
every representative gives the requested abelian ray restriction and
admissible signed action on the original six roots. No independent
choice of each Frobenius factor. -/
theorem source_ray_conjugacy (hdim:Module.finrank ℚ E=1∨Module.finrank ℚ E=2)
    (c s D t z:E)(hc:c≠0)(hD:D≠0)(ht:t≠0)
    (hsq:c^3*(s^3+1/4)=D*t^2)(hz:z^2=D)
    (R:IntermediateField E Ω)[Normal E R]
    (artin:Aut E R≃*A)(r:Aut E R):
    ∃d:Data E (M (Ω:=Ω) c s),
      d.c=c ∧ d.s=s ∧
      ∃κ:Aut E (M (Ω:=Ω) c s ⊔ R : IntermediateField E Ω),
      ∀v:Aut E (M (Ω:=Ω) c s ⊔ R : IntermediateField E Ω),
      ∃g:Aut E (M (Ω:=Ω) c s),
        admissible (encode d g) ∧
        (∀x:M (Ω:=Ω) c s,(v*κ*v⁻¹) (inclusion le_sup_left x)=inclusion le_sup_left (g x)) ∧
        (∀x:R,(v*κ*v⁻¹) (inclusion le_sup_right x)=inclusion le_sup_right (r x)):=by
  obtain ⟨τ,ρ,hτ,Hτ,Hρ⟩:=actual_roots (Ω:=Ω) c s
  let d:=dataOf τ ρ hτ Hτ c s D t z hc hD ht Hρ hsq hz
  let M0:=M (Ω:=Ω) c s
  let L:IntermediateField E Ω:=M0⊔R
  letI : Algebra M0 L:=(inclusion le_sup_left).toAlgebra
  letI : Algebra R L:=(inclusion le_sup_right).toAlgebra
  letI : IsScalarTower E M0 L:=IsScalarTower.of_algHom (inclusion le_sup_left)
  letI : IsScalarTower E R L:=IsScalarTower.of_algHom (inclusion le_sup_right)
  have Ht:∀ i j:Fin 3,∃g:Aut E M0,g (d.tau i)=d.tau j:=actual_transitive hdim τ Hτ
  obtain ⟨κ,HR,HM,_⟩:=common_normal_ray_fiber (L:=L) d artin r Ht
  refine ⟨d,rfl,rfl,κ,?_⟩
  intro v
  let k:Aut E L:=v*κ*v⁻¹
  let g:Aut E M0:=AlgEquiv.restrictNormalHom M0 k
  have hM:admissible (encode d g):=by
    unfold g k
    rw [map_mul,map_mul,map_inv]
    have H:=conjugacy_admissible (encode d (AlgEquiv.restrictNormalHom M0 v))
      (encode d (AlgEquiv.restrictNormalHom M0 κ)) HM
    rw [←encode_conj] at H
    exact H
  have hR:AlgEquiv.restrictNormalHom R k=r:=by
    apply artin.injective
    unfold k
    simp only [map_mul,map_inv,HR]
    simp
  refine ⟨g,hM,?_,?_⟩
  · intro x
    exact (AlgEquiv.restrictNormal_commutes k M0 x).symm
  · intro x
    have H:=AlgEquiv.restrictNormal_commutes k R x
    change algebraMap R L ((AlgEquiv.restrictNormalHom R k) x)=_ at H
    rw [hR] at H
    exact H.symm
#print axioms source_finite
#print axioms source_ray_conjugacy
end D5RaySourceCompositum

