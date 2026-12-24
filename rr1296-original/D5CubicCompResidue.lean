import D5CubicComplement
namespace D5CubicCompResidue
open Polynomial D5CubicLinearSplit D5CubicComplement
variable {K:Type*}[Field K]

/-- The actual monic quadratic complement is separable at the original
    nonzero simple cubic root. Explicit discriminant/Bezout: 4Q−(Q')²=3α². -/
theorem compQ_separable (α:K)(hα:α≠0)(h3:(3:K)≠0):
    (compQ α).Separable:=by
  let k:K:=(3*α^2)⁻¹
  have Hk:k*(3*α^2)=1:=inv_mul_cancel₀ (mul_ne_zero h3 (pow_ne_zero _ hα))
  change IsCoprime (compQ α) (compQ α).derivative
  have Hd:(compQ α).derivative=C (2:K)*X+C α:=by
    simp [compQ,derivative_pow]
  rw [Hd]
  refine ⟨C (4*k),-(C k)*(C (2:K)*X+C α),?_⟩
  have H:C k*C (3*α^2)=1:=by rw [←map_mul,Hk,map_one]
  unfold compQ
  simp only [map_mul,map_ofNat,map_pow] at H ⊢
  linear_combination H

theorem compQ_monic {R:Type*}[CommRing R][Nontrivial R](α:R):
    (compQ α).Monic:=by
  unfold compQ
  rw [add_assoc]
  apply monic_X_pow_add
  compute_degree!

variable {p:ℕ}[Fact p.Prime]

/-- The same original lifted simple root α gives true unit of the
    complement's beta denominator, with original Z congruent to α. -/
theorem padic_compQ_unit (α Z:ℤ_[p])(hα:PadicInt.toZMod α≠0)
    (h3:(3:ZMod p)≠0)(hZ:PadicInt.toZMod Z=PadicInt.toZMod α):
    IsUnit (AdjoinRoot.of (compQ α) Z-AdjoinRoot.root (compQ α)):=by
  apply complement_linear_unit
  apply D5PadicSplitUnits.unit_of_residue_ne_zero
  simp only [map_add,map_mul,map_pow,hZ]
  have H:(PadicInt.toZMod α)^2+PadicInt.toZMod α*PadicInt.toZMod α+(PadicInt.toZMod α)^2=
      3*(PadicInt.toZMod α)^2:=by ring
  rw [H]
  exact mul_ne_zero h3 (pow_ne_zero _ hα)

#print axioms compQ_separable
#print axioms compQ_monic
#print axioms padic_compQ_unit
end D5CubicCompResidue
