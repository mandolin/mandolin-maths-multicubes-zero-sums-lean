import D5RaySourceCompositum
import D5RayFixedClassPrime
namespace D5RaySourcePrepared
open NumberField D5RayActualGroup D5RayQuadraticCubicIrred D5RaySourceSplittingField D5RaySourceCompositum D5RayFixedClassPrime IntermediateField
variable {E Ω:Type*}[Field E][NumberField E][Field Ω][CharZero Ω][Algebra E Ω][IsAlgClosed Ω]
variable {A:Type*}[CommGroup A]
/-- End-to-end algebraic preparation for the source Lemma fiveray:
construct the actual splitting field from the given c,s, the actual
finite normal compositum with the supplied ray class field, and one
fixed admissible/Artin conjugacy class together with its pre-prime
common integer denominator and actual integral root numerators.
Ray class reciprocity enters solely as the specified artin equivalence. -/
theorem original_prepare (hdim:Module.finrank ℚ E=1∨Module.finrank ℚ E=2)
    (c s D t z:E)(hc:c≠0)(hD:D≠0)(ht:t≠0)
    (hsq:c^3*(s^3+1/4)=D*t^2)(hz:z^2=D)
    (R:IntermediateField E Ω)[Normal E R][FiniteDimensional E R]
    (artin:Aut E R≃*A)(ray:Aut E R):
    let M0:=M (Ω:=Ω) c s
    let L:IntermediateField E Ω:=M0⊔R
    letI : Algebra M0 L:=(inclusion le_sup_left).toAlgebra
    letI : Algebra R L:=(inclusion le_sup_right).toAlgebra
    letI : IsScalarTower E M0 L:=IsScalarTower.of_algHom (inclusion le_sup_left)
    letI : IsScalarTower E R L:=IsScalarTower.of_algHom (inclusion le_sup_right)
    letI : NumberField L:=NumberField.of_module_finite E L
    ∃d:Data E M0,d.c=c ∧ d.s=s ∧ Nonempty (Prepared (L:=L) d ray):=by
  obtain ⟨τ,ρ,hτ,Hτ,Hρ⟩:=actual_roots (Ω:=Ω) c s
  let d:=dataOf τ ρ hτ Hτ c s D t z hc hD ht Hρ hsq hz
  let M0:=M (Ω:=Ω) c s
  let L:IntermediateField E Ω:=M0⊔R
  letI : Algebra M0 L:=(inclusion le_sup_left).toAlgebra
  letI : Algebra R L:=(inclusion le_sup_right).toAlgebra
  letI : IsScalarTower E M0 L:=IsScalarTower.of_algHom (inclusion le_sup_left)
  letI : IsScalarTower E R L:=IsScalarTower.of_algHom (inclusion le_sup_right)
  letI : NumberField L:=NumberField.of_module_finite E L
  have Ht:∀ i j:Fin 3,∃g:Aut E M0,g (d.tau i)=d.tau j:=actual_transitive hdim τ Hτ
  exact ⟨d,rfl,rfl,prepare (L:=L) d artin ray Ht⟩
#print axioms original_prepare
end D5RaySourcePrepared
