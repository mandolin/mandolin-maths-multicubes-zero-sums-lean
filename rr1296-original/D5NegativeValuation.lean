import D5NegativeZNorm
namespace D5NegativeValuation
open D5NegativeZNorm D5SixNormBridge D5OuterLocalBridge
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

theorem reciprocal_small (Z:KP)(hz:Z≠0)(hv:Padic.valuation Z<0):
    ∃ t:ZP,Z*(t:KP)=1 ∧ PadicInt.toZMod t=0:=by
  have H:‖Z⁻¹‖<1:=by
    rw [norm_inv,Padic.norm_eq_zpow_neg_valuation hz,←zpow_neg,neg_neg]
    exact zpow_lt_one_of_neg₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) hv
  let t:ZP:=⟨Z⁻¹,H.le⟩
  have ht:‖t‖<1:=H
  obtain ⟨a,ha⟩:=(PadicInt.norm_lt_one_iff_dvd t).1 ht
  refine ⟨t,mul_inv_cancel₀ hz,?_⟩
  rw [ha,map_mul,map_natCast,ZMod.natCast_self,zero_mul]

theorem actual_negative_valuation_seed (d:ZP)(A C0 Z h k:KP)(hz:Z≠0)(hv:Padic.valuation Z<0)
    (h2:(2:ZMod p)≠0)(hH:h^2+A*k^2=C0*(Z^3-(d:KP))):
    ∃ w:Six (d:KP) A,w*star w=beta (d:KP) A C0 Z:=by
  obtain ⟨t,hzt,ht⟩:=reciprocal_small Z hz hv
  exact negative_Z_seed d t A C0 Z h k hzt ht h2 hH

#print axioms reciprocal_small
#print axioms actual_negative_valuation_seed
end D5NegativeValuation

