import D5NormUnitSquareScale
namespace D5EvenValNorm
open D5SixNormBridge D5OuterLocalBridge D5NormUnitSquareScale D5PadicUnitBetaSeed D5CompanionPadicSeed
open D5PadicSplitNonunitFull
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]
/-- Complete nonnegative-z even valuation branch at p≥5 when d,C0 are
    residue units. A may have arbitrarily large positive even valuation.
    No local reciprocity premise: use finite residue norm and Hensel;
    if one beta factor is bad, restore it using the total conic. -/
theorem even_val_seed (d A C0 Z:ZP)(h k:KP)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hd:PadicInt.toZMod d≠0)(hc:PadicInt.toZMod C0≠0)
    (ha:A≠0)(he:Even A.valuation)(hz:(Z:KP)^3-(d:KP)≠0)
    (hC:h^2+(A:KP)*k^2=(C0:KP)*((Z:KP)^3-(d:KP))):
    ∃ w:Six (d:KP) (A:KP),w*star w=beta (d:KP) (A:KP) (C0:KP) (Z:KP):=by
  obtain ⟨B,hB,s,hs,hAB⟩:=padic_even_unit_square A ha he
  have hB0:PadicInt.toZMod B≠0:=isUnit_iff_ne_zero.mp (hB.map PadicInt.toZMod)
  by_cases hZ:(PadicInt.toZMod Z)^3=PadicInt.toZMod d
  · obtain ⟨α,hα,hαZ,_,_⟩:=padic_bad_root d Z hd h3 hZ
    have hα0:PadicInt.toZMod α≠0:=by
      intro H
      have HH:=congrArg PadicInt.toZMod hα
      rw [map_pow,H,zero_pow (by decide:3≠0)] at HH
      exact hd HH.symm
    have hα':(α:KP)^3=(d:KP):=by
      have HH:=congrArg (PadicInt.Coe.ringHom (p:=p)) hα
      rw [map_pow] at HH
      exact HH
    have HC:h^2+(B:KP)*(s*k)^2=(C0:KP)*((Z:KP)^3-(α:KP)^3):=by rw [hα'];rw [hAB] at hC;linear_combination hC
    have HW:=actual_one_bad_unit_seed α B C0 Z h (s*k) hα0 h2 h3 hB0 hc hαZ.symm (by rw [hα'];exact hz) HC
    rw [hα'] at HW
    obtain ⟨w,hw⟩:=HW
    exact square_scale (d:KP) (A:KP) (B:KP) (C0:KP) (Z:KP) s hs hAB w hw
  · obtain ⟨w,hw⟩:=actual_unit_beta_seed d B C0 Z hd h2 h3 hB0 hc (sub_ne_zero.mpr hZ)
    exact square_scale (d:KP) (A:KP) (B:KP) (C0:KP) (Z:KP) s hs hAB w hw

#print axioms even_val_seed
end D5EvenValNorm

