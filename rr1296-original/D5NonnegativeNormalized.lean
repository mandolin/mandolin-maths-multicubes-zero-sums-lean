import D5NonnegativeLocalTest
namespace D5NonnegativeNormalized
open Polynomial D5SixNormBridge D5OuterLocalBridge D5NormScaleSwap D5NonnegativeLocalTest
open D5ResidueCubic D5IntegralTransfer D5PadicSplitUnits
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

/-- Ordered original U,V data with nonnegative normalized Z. The
    integral normalized record is constructed, not supplied.
    Square test refers to the actual same normalized local data. -/
theorem actual_nonnegative_ordered (d U V c Z X Y:KP)(hU:U≠0)(hV:V≠0)
    (hD:4*d= -(U^3+V^3))(hCraw:c= -4/3)(hZ:d≠Z^3)
    (hR:0≤Padic.valuation (U/V))(hZn:0≤Padic.valuation (Z/V))
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (hTest:∀ r d0 c0 z:ZP,(r:KP)=U/V→(d0:KP)=d/V^3→(c0:KP)=c→(z:KP)=Z/V→
      ¬Even r.valuation→∀ f:Polynomial (ZMod p),Irreducible f→f.Monic→f∣cub (PadicInt.toZMod d0)→
        IsUnit (AdjoinRoot.mk f (C (PadicInt.toZMod c0)*(C (PadicInt.toZMod z)-Polynomial.X)))→
        ∃ a:AdjoinRoot f,IsUnit a∧a^2=AdjoinRoot.mk f (C (PadicInt.toZMod c0)*(C (PadicInt.toZMod z)-Polynomial.X))):
    ∃ w:Six d (U*V),w*star w=beta d (U*V) (c*V) Z:=by
  let r:ZP:=⟨U/V,(Padic.norm_le_one_iff_val_nonneg _).2 hR⟩
  let z:ZP:=⟨Z/V,(Padic.norm_le_one_iff_val_nonneg _).2 hZn⟩
  have h4:(4:ZMod p)≠0:=by rw [show (4:ZMod p)=(2:ZMod p)^2 by ring];exact pow_ne_zero _ h2
  have hu4:IsUnit (4:ZP):=unit_of_residue_ne_zero _ (by rw [map_ofNat];exact h4)
  have hu3:IsUnit (3:ZP):=unit_of_residue_ne_zero _ (by rw [map_ofNat];exact h3)
  let d0:=divUnit (-(r^3+1)) 4 hu4
  let c0:=divUnit (-4:ZP) 3 hu3
  have hd0:(d0:KP)= -((U/V)^3+1)/4:=by
    change PadicInt.Coe.ringHom d0=_
    unfold d0
    rw [map_divUnit]
    simp only [map_neg,map_add,map_pow,map_one,map_ofNat,r]
    rfl
  have hd:d=V^3*(d0:KP):=by rw [hd0];field_simp;linear_combination hD
  have hdn:(d0:KP)=d/V^3:=by rw [hd];field_simp
  have hc0:(c0:KP)=c:=by
    change PadicInt.Coe.ringHom c0=_
    unfold c0
    rw [map_divUnit]
    simp only [map_neg,map_ofNat,hCraw]
  have hD0:4*d0= -(r^3+1):=by
    apply Subtype.coe_injective
    change (4:ZP).val*(d0:KP)= -((r:KP)^3+1)
    rw [hd0]
    change (4:KP)*(-((U/V)^3+1)/4)= -((U/V)^3+1)
    ring
  have hR0:r≠0:=by
    intro E
    have EE:(r:KP)=0:=by rw [E,PadicInt.coe_zero]
    exact div_ne_zero hU hV EE
  have hcz:PadicInt.toZMod c0≠0:=by
    have H:IsUnit c0:=by
      unfold c0 divUnit
      exact hu4.neg.mul (Units.isUnit _)
    exact isUnit_iff_ne_zero.mp (H.map PadicInt.toZMod)
  have hz:(z:KP)^3-(d0:KP)≠0:=by
    intro E
    apply hZ
    have E':(Z/V)^3=(d0:KP):=sub_eq_zero.mp E
    rw [hd,←E']
    field_simp
  have HC:(Y/V)^2+(r:KP)*(X/V)^2=(c0:KP)*((z:KP)^3-(d0:KP)):=by
    rw [hc0]
    change (Y/V)^2+(U/V)*(X/V)^2=c*((Z/V)^3-(d0:KP))
    field_simp
    rw [hd] at hC
    linear_combination hC
  obtain ⟨w,hw⟩:=nonnegative_local_test d0 r c0 z (Y/V) (X/V) hR0 h2 h3 hcz hD0 hz HC
    (hTest r d0 c0 z rfl hdn hc0 rfl)
  rw [hc0] at hw
  exact norm_scale (d0:KP) d (r:KP) U V c (z:KP) Z hV (by change U=V*(U/V);field_simp) hd
    (by change Z=V*(Z/V);field_simp) w hw
#print axioms actual_nonnegative_ordered
end D5NonnegativeNormalized

