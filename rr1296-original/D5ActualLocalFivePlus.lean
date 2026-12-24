import D5NonnegativeNormalized
namespace D5ActualLocalFivePlus
open Polynomial D5SixNormBridge D5OuterLocalBridge D5ResidueCubic
open D5NegativeBothOrders D5NonnegativeNormalized D5NormPairSwap
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

/-- Only original unit factors in the actual normalized cubic require
    square tests, and only in odd valuation. -/
def OrderedTest (d U V c Z:KP):Prop:=
  ∀ r d0 c0 z:ZP,(r:KP)=U/V→(d0:KP)=d/V^3→(c0:KP)=c→(z:KP)=Z/V→
      ¬Even r.valuation→∀ f:Polynomial (ZMod p),Irreducible f→f.Monic→f∣cub (PadicInt.toZMod d0)→
        IsUnit (AdjoinRoot.mk f (C (PadicInt.toZMod c0)*(C (PadicInt.toZMod z)-X)))→
        ∃ a:AdjoinRoot f,IsUnit a∧a^2=AdjoinRoot.mk f (C (PadicInt.toZMod c0)*(C (PadicInt.toZMod z)-X))

/-- Entire original p>=5 local fivetest sufficiency, both actual
    integer/negative normalized Z and either local order. The required
    square test is precisely the selected order's actual residue test.
    No quadratic reciprocity or Hasse seed required as premise. -/
theorem actual_p5plus_local_seed (d U V c Z X Y:KP)
    (hU:U≠0)(hV:V≠0)(hZ:Z≠0)(hD:4*d= -(U^3+V^3))(hc:c= -4/3)(hz:d≠Z^3)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (htV:Padic.valuation V≤Padic.valuation U→OrderedTest d U V c Z)
    (htU:Padic.valuation U<Padic.valuation V→OrderedTest d V U c Z):
    ∃ w:Six d (U*V),w*star w=beta d (U*V) (c*V) Z:=by
  by_cases hv:Padic.valuation Z<min (Padic.valuation U) (Padic.valuation V)
  · exact negative_both_orders d U V c Z X Y hU hV hZ hD hv h2 hC
  · by_cases hVmin:Padic.valuation V≤Padic.valuation U
    · have hR:0≤Padic.valuation (U/V):=by rw [div_eq_mul_inv,Padic.valuation_mul hU (inv_ne_zero hV),Padic.valuation_inv];omega
      have hZ0:0≤Padic.valuation (Z/V):=by
        rw [div_eq_mul_inv,Padic.valuation_mul hZ (inv_ne_zero hV),Padic.valuation_inv]
        rw [min_eq_right hVmin] at hv
        omega
      exact actual_nonnegative_ordered d U V c Z X Y hU hV hD hc hz hR hZ0 h2 h3 hC (htV hVmin)
    · have hUmin:Padic.valuation U<Padic.valuation V:=by omega
      have hR:0≤Padic.valuation (V/U):=by rw [div_eq_mul_inv,Padic.valuation_mul hV (inv_ne_zero hU),Padic.valuation_inv];omega
      have hZ0:0≤Padic.valuation (Z/U):=by
        rw [div_eq_mul_inv,Padic.valuation_mul hZ (inv_ne_zero hU),Padic.valuation_inv]
        rw [min_eq_left (le_of_lt hUmin)] at hv
        omega
      have hD':4*d= -(V^3+U^3):=by simpa [add_comm] using hD
      have hC':U*X^2+V*Y^2=c*(Z^3-d):=by simpa [add_comm] using hC
      obtain ⟨w,hw⟩:=actual_nonnegative_ordered d V U c Z Y X hV hU hD' hc hz hR hZ0 h2 h3 hC' (htU hUmin)
      exact pair_swap_seed d U V c Z hU w hw

#print axioms actual_p5plus_local_seed
end D5ActualLocalFivePlus

