import D5SmallPrimeNormClass
namespace D5AllLocalOrder
open Polynomial D5SixNormBridge D5OuterLocalBridge D5NormScaleSwap D5NormPairSwap
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

/-- A normalized solver for every integral ratio r is transported to
    the same original U,V,X,Y,Z, allowing either local order.
    This version does not require 2 or 3 to be residual units. -/
def Solver (c:KP):Prop:=∀ (r:ZP) (z h k:KP), (r:KP)≠0→z^3-(-(((r:KP)^3+1)/4))≠0→
    h^2+(r:KP)*k^2=c*(z^3-(-(((r:KP)^3+1)/4)))→
    ∃ w:Six (-(((r:KP)^3+1)/4)) (r:KP),w*star w=beta (-(((r:KP)^3+1)/4)) (r:KP) c z

theorem ordered (d U V c Z X Y:KP)(hU:U≠0)(hV:V≠0)
    (hD:4*d= -(U^3+V^3))(hZ:d≠Z^3)(hR:0≤Padic.valuation (U/V))
    (hC:V*Y^2+U*X^2=c*(Z^3-d))(hs:Solver (p:=p) c):
    ∃ w:Six d (U*V),w*star w=beta d (U*V) (c*V) Z:=by
  let r:ZP:=⟨U/V,(Padic.norm_le_one_iff_val_nonneg _).2 hR⟩
  let d0:KP:= -(((r:KP)^3+1)/4)
  have hd:d=V^3*d0:=by unfold d0;change d=V^3*(-(((U/V)^3+1)/4));field_simp;linear_combination hD
  have hz:(Z/V)^3-d0≠0:=by
    intro E
    apply hZ
    rw [hd,←sub_eq_zero.mp E]
    field_simp
  have HC:(Y/V)^2+(r:KP)*(X/V)^2=c*((Z/V)^3-d0):=by
    change (Y/V)^2+(U/V)*(X/V)^2=c*((Z/V)^3-d0)
    field_simp
    rw [hd] at hC
    linear_combination hC
  obtain ⟨w,hw⟩:=hs r (Z/V) (Y/V) (X/V) (div_ne_zero hU hV) hz HC
  exact norm_scale d0 d (r:KP) U V c (Z/V) Z hV (by change U=V*(U/V);field_simp) hd
    (by field_simp) w hw

theorem both_orders (d U V c Z X Y:KP)(hU:U≠0)(hV:V≠0)
    (hD:4*d= -(U^3+V^3))(hZ:d≠Z^3)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))(hs:Solver (p:=p) c):
    ∃ w:Six d (U*V),w*star w=beta d (U*V) (c*V) Z:=by
  by_cases H:Padic.valuation V≤Padic.valuation U
  · exact ordered d U V c Z X Y hU hV hD hZ (by rw [div_eq_mul_inv,Padic.valuation_mul hU (inv_ne_zero hV),Padic.valuation_inv];omega) hC hs
  · have H':0≤Padic.valuation (V/U):=by rw [div_eq_mul_inv,Padic.valuation_mul hV (inv_ne_zero hU),Padic.valuation_inv];omega
    obtain ⟨w,hw⟩:=ordered d V U c Z Y X hV hU (by simpa [add_comm] using hD) hZ H' (by simpa [add_comm] using hC) hs
    exact pair_swap_seed d U V c Z hU w hw
#print axioms ordered
#print axioms both_orders
end D5AllLocalOrder
