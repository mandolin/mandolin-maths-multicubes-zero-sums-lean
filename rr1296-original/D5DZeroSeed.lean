import D5SplitBetaNoGuard
namespace D5DZeroSeed
open Polynomial D5SixNormBridge D5OuterLocalBridge D5PadicDZeroSplit D5PadicSplitUnits D5SplitBetaNoGuard
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]
/-- Normalized d=−(r³+1)/4 has zero residue; then -r is a square
    at odd p and the original beta is automatically a norm. -/
theorem d_zero_seed (d r C0 Z:ZP)(hD:4*d= -(r^3+1))(hd:PadicInt.toZMod d=0)
    (h2:(2:ZMod p)≠0):
    ∃ w:Six (d:KP) (r:KP),w*star w=beta (d:KP) (r:KP) (C0:KP) (Z:KP):=by
  let bar:ZP→+*ZMod p:=PadicInt.toZMod
  have hR:(bar r)^3+1=0:=by
    have E:=congrArg bar hD
    simp only [map_mul,map_neg,map_add,map_pow,map_one,map_ofNat] at E
    rw [show bar d=0 from hd,mul_zero] at E
    exact neg_eq_zero.mp E.symm
  have hr0:bar r≠0:=by intro H;rw [H,zero_pow (by decide:3≠0),zero_add] at hR;exact one_ne_zero hR
  obtain ⟨j0,hj0⟩:=cubic_zero_split (bar r) 1 one_ne_zero (by simpa using hR)
  have HJ:j0^2= -bar (r*1):=by simpa only [map_mul,map_one,mul_one] using hj0
  obtain ⟨j,hj,hju⟩:=D5PadicGeneralUnitAll.padic_split_from_residue r 1 h2 hr0 (by simpa only [map_one] using one_ne_zero) j0 HJ
  have hj':(j:KP)^2= -(r:KP):=by
    have H:=congrArg (PadicInt.Coe.ringHom (p:=p)) hj
    simp only [map_pow,map_neg,map_mul,map_one,mul_one] at H
    exact H
  exact split_beta_seed (d:KP) (r:KP) (C0:KP) (Z:KP) (j:KP) (by norm_num) hj' (PadicInt.coe_ne_zero.mpr hju.ne_zero)
#print axioms d_zero_seed
end D5DZeroSeed

