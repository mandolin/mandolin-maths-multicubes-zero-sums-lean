import D5RayPrimeIdealNorm
import D5RealNormActual
namespace D5ActualAllPlaces
open Polynomial D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge
open D5SmallPrimeNormClass D5ActualSmallPrimes D5ActualLocalFivePlus
variable {p:ℕ} [Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]

def LocalRec (p:ℕ)[Fact p.Prime]:Prop:=∀ r:ℤ_[p],
    Irreducible (Polynomial.X^3-C (-(((r:ℚ_[p])^3+1)/4)))→
    (¬∃ j:ℚ_[p],j^2= -(r:ℚ_[p]))→CardTwo (-(((r:ℚ_[p])^3+1)/4)) (r:ℚ_[p])

/-- Actual local norm conditions in all rational completions.
    Only two precise standard deep-number-theory inputs remain:
    actual irreducible nonsplit small-prime norm classes, and
    original odd-val residue square tests selected by the ray. -/
theorem all_finite (d U V c Z X Y:KP)
    (hU:U≠0)(hV:V≠0)(hZ:Z≠0)(hD:4*d= -(U^3+V^3))(hc:c= -4/3)(hz:d≠Z^3)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (hRec:p=2∨p=3→LocalRec p)
    (htV:5≤p→Padic.valuation V≤Padic.valuation U→OrderedTest d U V c Z)
    (htU:5≤p→Padic.valuation U<Padic.valuation V→OrderedTest d V U c Z):
    ∃ w:Six d (U*V),w*star w=beta d (U*V) (c*V) Z:=by
  by_cases H2:p=2
  · subst p;exact actual_padic2 d U V c Z X Y hU hV hD hz hc hC (hRec (Or.inl rfl))
  by_cases H3:p=3
  · subst p;exact actual_padic3 d U V c Z X Y hU hV hD hz hc hC (hRec (Or.inr rfl))
  have h5:5≤p:=by
    have H: p.Prime:=Fact.out
    have H1:=H.two_le
    have H4:p≠4:=by intro E;rw [E] at H;exact (by decide:¬Nat.Prime 4) H
    omega
  have hp2:(2:ZMod p)≠0:=by
    change ¬((2:ℕ):ZMod p)=0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hp3:(3:ZMod p)≠0:=by
    change ¬((3:ℕ):ZMod p)=0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact actual_p5plus_local_seed d U V c Z X Y hU hV hZ hD hc hz hp2 hp3 hC (htV h5) (htU h5)

theorem all_infinite (d U V c Z X Y:ℝ)
    (hd:d≠0)(hU:U≠0)(hV:V≠0)(hc:c≠0)(hz:d≠Z^3)
    (hC:V*Y^2+U*X^2=c*(Z^3-d)):
    ∃ w:Six d (U*V),w*star w=beta d (U*V) (c*V) Z:=by
  have H:(V*Y)^2+(U*V)*X^2=(c*V)*(Z^3-d):=by linear_combination V*hC
  exact D5RealNormActual.real_actual_seed d (U*V) (c*V) Z (V*Y) X hd
    (mul_ne_zero hU hV) H (mul_ne_zero (mul_ne_zero hc hV) (sub_ne_zero.mpr (Ne.symm hz)))
#print axioms all_finite
#print axioms all_infinite
end D5ActualAllPlaces
