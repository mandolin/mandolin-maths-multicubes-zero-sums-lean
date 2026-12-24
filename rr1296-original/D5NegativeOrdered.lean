import D5NormPairSwap
namespace D5NegativeOrdered
open QuadraticAlgebra D5SixNormBridge D5OuterLocalBridge D5NormPairSwap D5NegativeNormalized D5IntegralTransfer
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

/-- At p odd, the local order making U/V integral automatically makes
    the normalized cubic parameter d0 integral. This discharges the
    last arithmetic premise of the negative-z branch. -/
theorem ordered_negative_seed (d U V c Z X Y:KP)(hV:V≠0)(hD:4*d= -(U^3+V^3))
    (hR:0≤Padic.valuation (U/V))(hZ:Z/V≠0)(hv:Padic.valuation (Z/V)<0)
    (h2:(2:ZMod p)≠0)(hC:V*Y^2+U*X^2=c*(Z^3-d)):
    ∃ W:Six d (U*V),W*star W=beta d (U*V) (c*V) Z:=by
  let r:ZP:=⟨U/V,(Padic.norm_le_one_iff_val_nonneg _).2 hR⟩
  have h4:(4:ZMod p)≠0:=by rw [show (4:ZMod p)=(2:ZMod p)^2 by ring];exact pow_ne_zero _ h2
  have hu4:IsUnit (4:ZP):=D5PadicSplitUnits.unit_of_residue_ne_zero _ (by rw [map_ofNat];exact h4)
  let d0:=divUnit (-(r^3+1)) 4 hu4
  have hd0:(d0:KP)= -((U/V)^3+1)/4:=by
    change PadicInt.Coe.ringHom d0=_
    unfold d0
    rw [map_divUnit]
    simp only [map_neg,map_add,map_pow,map_one,map_ofNat,r]
    rfl
  have hd:d=V^3*(d0:KP):=by
    rw [hd0]
    field_simp
    linear_combination hD
  exact normalized_negative_seed d0 d U V c Z X Y hV hd hZ hv h2 hC
#print axioms ordered_negative_seed
end D5NegativeOrdered

