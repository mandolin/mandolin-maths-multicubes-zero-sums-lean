import D5FactorUnitBridge
namespace D5RamifiedCompanion
open Polynomial D5CubicLinearSplit D5CubicComplement D5CubicCompResidue D5GeneralSquareCRT
open D5FactorUnitBridge D5ResidueCubic D5PadicResidue D5ActualPadicNorm D5FiniteFreeAdic
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
/-- At the one bad root all companion factors are true unit beta.
    The source fivetest square-unit assumption only needs to apply to
    original cubic factors at which beta is a unit. -/
theorem companion_square (α C0 Z:ZP)(hα:PadicInt.toZMod α≠0)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hc:PadicInt.toZMod C0≠0)
    (hz:PadicInt.toZMod Z=PadicInt.toZMod α)
    (ht:∀ f:Polynomial (ZMod p),Irreducible f→f.Monic→f∣cub ((PadicInt.toZMod α)^3)→
        IsUnit (AdjoinRoot.mk f (C (PadicInt.toZMod C0)*(C (PadicInt.toZMod Z)-X)))→
        ∃ a:AdjoinRoot f,IsUnit a∧a^2=AdjoinRoot.mk f (C (PadicInt.toZMod C0)*(C (PadicInt.toZMod Z)-X))):
    ∃ a:AdjoinRoot (compQ α),IsUnit a∧a^2=AdjoinRoot.mk (compQ α) (C C0*(C Z-X)):=by
  let bar:ZP→+*ZMod p:=PadicInt.toZMod
  let F:=compQ α
  let G:=C C0*(C Z-X)
  let F0:=compQ (bar α)
  let G0:=C (bar C0)*(C (bar Z)-X)
  have hF:F.map bar=F0:=by simp [F,F0,compQ]
  have hG:G.map bar=G0:=by simp [G,G0]
  have hP: (cub ((bar α)^3))=lin (bar α)*F0:=(cubic_factor ((bar α)^3) (bar α) rfl)
  have hG0:IsUnit (AdjoinRoot.mk F0 G0):=by
    simp only [G0,map_mul,map_sub,AdjoinRoot.mk_C]
    apply IsUnit.mul
    · exact (isUnit_iff_ne_zero.mpr hc).map (AdjoinRoot.of _)
    · apply complement_linear_unit
      apply isUnit_iff_ne_zero.mpr
      change (bar Z)^2+bar α*bar Z+(bar α)^2≠0
      rw [hz]
      have E:(bar α)^2+bar α*bar α+(bar α)^2=3*(bar α)^2:=by ring
      rw [E]
      exact mul_ne_zero h3 (pow_ne_zero _ hα)
  have H:∃ a:AdjoinRoot F0,IsUnit a∧a^2=AdjoinRoot.mk F0 G0:=by
    apply poly_factor_square F0 G0 (compQ_monic _) (compQ_separable _ hα h3)
    intro f hf hm hd
    have Hf:f∣cub ((bar α)^3):=by rw [hP];exact dvd_mul_of_dvd_right hd _
    exact ht f hf hm Hf (factor_unit F0 f G0 hd hG0)
  have H':∃ a:AdjoinRoot (F.map bar),IsUnit a∧a^2=reduceEquiv F (Ideal.Quotient.mk (J F) (AdjoinRoot.mk F G)):=by
    rw [reduceEquiv_mk]
    rw [hF,hG]
    exact H
  obtain ⟨a,ha,hu⟩:=padic_square_lift F (compQ_monic α) _ (quotient_two_unit F h2) H'
  letI:=padic_adjoinRoot_henselian F (compQ_monic α)
  letI:IsLocalHom (Ideal.Quotient.mk (J F)):=isLocalHom_of_le_jacobson_bot _ (HenselianRing.jac)
  exact ⟨a,hu.of_map (Ideal.Quotient.mk (J F)) a,ha⟩
#print axioms companion_square
end D5RamifiedCompanion

