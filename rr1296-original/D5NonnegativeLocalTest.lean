import D5DZeroSeed
namespace D5NonnegativeLocalTest
open Polynomial QuadraticAlgebra D5SixNormBridge D5OuterLocalBridge D5ResidueCubic D5DZeroSeed
open D5EvenValNorm D5RamifiedBetaSeed
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

/-- Complete normalized integral-z fivetest sufficiency at p≥5,
    including d residue zero, even positive parameter valuation, and
    odd valuation where actual factor square tests apply. -/
theorem nonnegative_local_test (d r C0 Z:ZP)(h k:KP)(hr:r≠0)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hc:PadicInt.toZMod C0≠0)
    (hD:4*d= -(r^3+1))(hz:(Z:KP)^3-(d:KP)≠0)
    (hH:h^2+(r:KP)*k^2=(C0:KP)*((Z:KP)^3-(d:KP)))
    (ht:¬Even r.valuation→∀ f:Polynomial (ZMod p),Irreducible f→f.Monic→f∣cub (PadicInt.toZMod d)→
      IsUnit (AdjoinRoot.mk f (C (PadicInt.toZMod C0)*(C (PadicInt.toZMod Z)-X)))→
      ∃ a:AdjoinRoot f,IsUnit a∧a^2=AdjoinRoot.mk f (C (PadicInt.toZMod C0)*(C (PadicInt.toZMod Z)-X))):
    ∃ w:Six (d:KP) (r:KP),w*star w=beta (d:KP) (r:KP) (C0:KP) (Z:KP):=by
  by_cases hd:PadicInt.toZMod d=0
  · exact d_zero_seed d r C0 Z hD hd h2
  · by_cases he:Even r.valuation
    · exact even_val_seed d r C0 Z h k h2 h3 hd hc hr he hz hH
    · exact ramified_beta_seed d r C0 Z h k h2 h3 hd hc hz hH (ht he)
#print axioms nonnegative_local_test
end D5NonnegativeLocalTest

