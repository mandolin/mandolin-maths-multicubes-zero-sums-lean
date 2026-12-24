import D5RayPrimitiveScale
namespace D5RayUnitValuation
open D5RayPrimitiveScale
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

theorem unit_valuation_zero (u:ZPˣ):Padic.valuation ((u:ZP):KP)=0:=by
  have h1:0≤Padic.valuation ((u:ZP):KP):=(Padic.norm_le_one_iff_val_nonneg ((u:ZP):KP)).1 (PadicInt.norm_le_one (u:ZP))
  have h2:0≤Padic.valuation (((u⁻¹:ZPˣ):ZP):KP):=(Padic.norm_le_one_iff_val_nonneg (((u⁻¹:ZPˣ):ZP):KP)).1 (PadicInt.norm_le_one ((u⁻¹:ZPˣ):ZP))
  have E:(((u⁻¹:ZPˣ):ZP):KP)=((u:ZP):KP)⁻¹:=by
    change (((u⁻¹:ZPˣ):ZP):KP)=((u:ZP):KP)⁻¹
    have H:=congrArg (PadicInt.Coe.ringHom (p:=p)) (show ((u⁻¹:ZPˣ):ZP)*(u:ZP)=1 from Units.inv_mul _)
    rw [map_mul,map_one] at H
    have hU:((u:ZP):KP)≠0:=isUnit_iff_ne_zero.mp ((Units.isUnit u).map (PadicInt.Coe.ringHom (p:=p)))
    apply mul_right_cancel₀ hU
    rw [inv_mul_cancel₀ hU]
    exact H
  rw [E,Padic.valuation_inv] at h2
  omega

/-- Primitive scaling leaves the exact positive odd/even valuation
    and normalized singleton ratio unchanged at all primes. -/
theorem scale_valuation_ratio (P Q:Fin 5→ZP)(u:ZPˣ)(h:∀ i,P i=(u:ZP)*Q i)
    (i j k:Fin 5)(hQ:(Q i:KP)+(Q j:KP)≠0):
    Padic.valuation ((P i:KP)+(P j:KP))=Padic.valuation ((Q i:KP)+(Q j:KP)) ∧
      (P k:KP)/((P i:KP)+(P j:KP))=(Q k:KP)/((Q i:KP)+(Q j:KP)):=by
  have hU:((u:ZP):KP)≠0:=isUnit_iff_ne_zero.mp ((Units.isUnit u).map (PadicInt.Coe.ringHom (p:=p)))
  have E (l:Fin 5):(P l:KP)=((u:ZP):KP)*(Q l:KP):=by
    have H:=congrArg (PadicInt.Coe.ringHom (p:=p)) (h l)
    rw [map_mul] at H
    exact H
  rw [E i,E j,←mul_add,E k]
  constructor
  · rw [Padic.valuation_mul hU hQ,unit_valuation_zero u,zero_add]
  · exact mul_div_mul_left _ _ hU

#print axioms unit_valuation_zero
#print axioms scale_valuation_ratio
end D5RayUnitValuation
