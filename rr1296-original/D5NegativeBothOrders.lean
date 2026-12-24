import D5NegativeOrdered
namespace D5NegativeBothOrders
open D5SixNormBridge D5OuterLocalBridge D5NormPairSwap D5NegativeOrdered
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
/-- Original fivetest negative-z branch in BOTH possible local orders.
    The sole valuation premise is original Z below both pair sums. -/
theorem negative_both_orders (d U V c Z X Y:KP)(hU:U≠0)(hV:V≠0)(hZ:Z≠0)
    (hD:4*d= -(U^3+V^3))
    (hv:Padic.valuation Z<min (Padic.valuation U) (Padic.valuation V))
    (h2:(2:ZMod p)≠0)(hC:V*Y^2+U*X^2=c*(Z^3-d)):
    ∃ W:Six d (U*V),W*star W=beta d (U*V) (c*V) Z:=by
  have hZU:Padic.valuation Z<Padic.valuation U:=lt_of_lt_of_le hv (min_le_left _ _)
  have hZV:Padic.valuation Z<Padic.valuation V:=lt_of_lt_of_le hv (min_le_right _ _)
  by_cases h:Padic.valuation V≤Padic.valuation U
  · have hR:0≤Padic.valuation (U/V):=by rw [div_eq_mul_inv,Padic.valuation_mul hU (inv_ne_zero hV),Padic.valuation_inv];omega
    have hZv:Padic.valuation (Z/V)<0:=by rw [div_eq_mul_inv,Padic.valuation_mul hZ (inv_ne_zero hV),Padic.valuation_inv];omega
    exact ordered_negative_seed d U V c Z X Y hV hD hR (div_ne_zero hZ hV) hZv h2 hC
  · have hR:0≤Padic.valuation (V/U):=by rw [div_eq_mul_inv,Padic.valuation_mul hV (inv_ne_zero hU),Padic.valuation_inv];omega
    have hZu:Padic.valuation (Z/U)<0:=by rw [div_eq_mul_inv,Padic.valuation_mul hZ (inv_ne_zero hU),Padic.valuation_inv];omega
    have hD':4*d= -(V^3+U^3):=by simpa [add_comm] using hD
    have hC':U*X^2+V*Y^2=c*(Z^3-d):=by simpa [add_comm] using hC
    obtain ⟨w,hw⟩:=ordered_negative_seed d V U c Z Y X hU hD' hR (div_ne_zero hZ hU) hZu h2 hC'
    exact pair_swap_seed d U V c Z hU w hw
#print axioms negative_both_orders
end D5NegativeBothOrders

