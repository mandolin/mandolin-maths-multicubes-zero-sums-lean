import D5HenselDeep
namespace D5ActualPadicNorm
open Polynomial D5PadicResidue D5ResidueCubic
variable {p:ℕ}[Fact p.Prime]
noncomputable def fCube (d:ℤ_[p]):Polynomial ℤ_[p]:=X^3-C d

theorem fCube_mod (d:ℤ_[p]):
    (fCube d).map PadicInt.toZMod=cub (PadicInt.toZMod d):=by
  simp [fCube,cub]

theorem quotient_two_unit (f:Polynomial ℤ_[p])(h2:(2:ZMod p)≠0):
    IsUnit (Ideal.Quotient.mk (J f) (2:AdjoinRoot f)):=by
  have H:IsUnit (2:AdjoinRoot (f.map PadicInt.toZMod)):=by
    have H2:IsUnit (2:ZMod p):=isUnit_iff_ne_zero.mpr h2
    simpa only [map_ofNat] using H2.map (AdjoinRoot.of (f.map PadicInt.toZMod))
  have H':IsUnit (reduceEquiv f (Ideal.Quotient.mk (J f) (2:AdjoinRoot f))):=by
    simpa only [map_ofNat] using H
  exact (isUnit_map_iff (reduceEquiv f) _).mp H'

/-- Actual original p-adic cubic algebra: the input condition is exactly
    square-unit at every monic irreducible factor of its residual cubic. -/
theorem cubic_factor_square_to_padic
    (d:ℤ_[p])(g:Polynomial ℤ_[p])
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hd:PadicInt.toZMod d≠0)
    (h:∀ q:Polynomial (ZMod p),Irreducible q→q.Monic→q∣cub (PadicInt.toZMod d)→
      ∃ r:AdjoinRoot q,IsUnit r ∧ r^2=AdjoinRoot.mk q (g.map PadicInt.toZMod)):
    ∃ a:AdjoinRoot (fCube d),IsUnit a ∧
      a^2=AdjoinRoot.mk (fCube d) g :=by
  let f:=fCube d
  have hm:f.Monic:=monic_X_pow_sub_C d (by decide)
  have h1:∃ r:AdjoinRoot (f.map PadicInt.toZMod),IsUnit r ∧
      r^2=reduceEquiv f (Ideal.Quotient.mk (J f) (AdjoinRoot.mk f g)):=by
    rw [reduceEquiv_mk]
    change ∃ r:AdjoinRoot ((fCube d).map PadicInt.toZMod),_ 
    rw [fCube_mod]
    exact D5ActualCubicFactors.actual_factor_square_unit _ hd h3 _ h
  obtain ⟨a,ha,hu⟩:=padic_square_lift f hm (AdjoinRoot.mk f g)
    (quotient_two_unit f h2) h1
  letI:=D5FiniteFreeAdic.padic_adjoinRoot_henselian f hm
  letI : IsLocalHom (Ideal.Quotient.mk (J f)):=isLocalHom_of_le_jacobson_bot _ (HenselianRing.jac)
  exact ⟨a,hu.of_map (Ideal.Quotient.mk (J f)) a,ha⟩

#print axioms fCube_mod
#print axioms quotient_two_unit
#print axioms cubic_factor_square_to_padic
end D5ActualPadicNorm
