import D5NormScaleSwap
namespace D5NegativeNormalized
open QuadraticAlgebra D5SixNormBridge D5OuterLocalBridge D5NormScaleSwap D5NegativeValuation
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]
/-- Actual local normalized negative-z branch in original U,V,Z,X,Y order. -/
theorem normalized_negative_seed (d0:ZP)(d U V c Z X Y:KP)(hV:V≠0)
    (hd:d=V^3*(d0:KP))(hZ:Z/V≠0)(hv:Padic.valuation (Z/V)<0)
    (h2:(2:ZMod p)≠0)(hC:V*Y^2+U*X^2=c*(Z^3-d)):
    ∃ W:Six d (U*V),W*star W=beta d (U*V) (c*V) Z:=by
  let r:=U/V
  let z:=Z/V
  have hC':(Y/V)^2+r*(X/V)^2=c*(z^3-(d0:KP)):=by
    dsimp [r,z]
    field_simp
    rw [hd] at hC
    linear_combination hC
  obtain ⟨w,hw⟩:=actual_negative_valuation_seed d0 r c z (Y/V) (X/V) hZ hv h2 hC'
  exact norm_scale (d0:KP) d r U V c z Z hV (by dsimp [r];field_simp) hd (by dsimp [z];field_simp) w hw
#print axioms normalized_negative_seed
end D5NegativeNormalized

