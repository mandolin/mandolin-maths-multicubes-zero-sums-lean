import D5SmallPrimeSplit
namespace D5SmallPrimeValuation
open Polynomial D5SmallPrimeCubic
variable {p:ℕ}[Fact p.Prime]

/-- True unit valuation, directly from integral unit coefficient
    and actual reduction. No local reciprocity premise. -/
theorem padic_unit_valuation (x:ℤ_[p])(hu:IsUnit x):
    x.valuation=0:=by
  by_contra h
  have hx:x≠0:=hu.ne_zero
  have H:=congrArg PadicInt.toZMod (PadicInt.unitCoeff_spec hx)
  simp only [map_mul,map_pow,map_natCast,ZMod.natCast_self,zero_pow h,mul_zero] at H
  exact isUnit_iff_ne_zero.mp (hu.map PadicInt.toZMod) H

theorem mod2_quadratic_unit (x:ZMod 2):x^2-x+1≠0:=by revert x;decide

theorem p2_quadratic_unit [Fact (Nat.Prime 2)] (r:ℤ_[2]):IsUnit (r^2-r+1):=by
  apply D5PadicSplitUnits.unit_of_residue_ne_zero
  simp only [map_add,map_sub,map_pow,map_one]
  exact mod2_quadratic_unit _

/-- In the actual p=2 normalized form r integral and even, d has
    valuation −2; hence the cubic is a field. -/
theorem padic2_even_cubic [Fact (Nat.Prime 2)] (r:ℤ_[2])
    (h:PadicInt.toZMod r=0):
    Irreducible (X^3-C (-( ((r:ℚ_[2])^3+1)/4))):=by
  let x:ℤ_[2]:=r^3+1
  have hU:IsUnit x:=by
    apply D5PadicSplitUnits.unit_of_residue_ne_zero
    simp only [x,map_add,map_pow,map_one,h,zero_pow (by decide:3≠0),zero_add]
    exact one_ne_zero
  have hVal:((x:ℤ_[2]):ℚ_[2]).valuation=0:=by rw [PadicInt.valuation_coe,padic_unit_valuation x hU];rfl
  have h4:(4:ℚ_[2]).valuation=2:=by
    rw [show (4:ℚ_[2])=2^2 by ring,Padic.valuation_pow]
    norm_num [Padic.valuation_p]
  have h4n:(4:ℚ_[2])≠0:=by norm_num
  have hx:(x:ℚ_[2])≠0:=PadicInt.coe_ne_zero.mpr hU.ne_zero
  apply padic_noncube_valuation
  change ((-((x:ℚ_[2])/4)).valuation % 3≠0)
  have Hneg:(-(1:ℚ_[2])).valuation=0:=by
    have HH:=Padic.valuation_pow (-(1:ℚ_[2])) 2
    rw [show (-(1:ℚ_[2]))^2=1 by ring,Padic.valuation_one] at HH
    omega
  rw [show -((x:ℚ_[2])/4)=(-1)*(x:ℚ_[2])*(4:ℚ_[2])⁻¹ by ring,
    Padic.valuation_mul (mul_ne_zero (by norm_num) hx) (inv_ne_zero h4n),
    Padic.valuation_mul (by norm_num) hx,Padic.valuation_inv,Hneg,hVal,h4]
  decide

/-- At p=2 with v₂(r+1)=1 the actual d has valuation −1. -/
theorem padic2_kone_cubic [Fact (Nat.Prime 2)] (r:ℤ_[2])
    (hk:(r+1).valuation=1)(hN:r+1≠0):
    Irreducible (X^3-C (-( ((r:ℚ_[2])^3+1)/4))):=by
  let x:ℤ_[2]:=r^2-r+1
  have hU:IsUnit x:=p2_quadratic_unit r
  have hX:(x:ℚ_[2])≠0:=PadicInt.coe_ne_zero.mpr hU.ne_zero
  have hR:((r+1:ℤ_[2]):ℚ_[2])≠0:=PadicInt.coe_ne_zero.mpr hN
  have hvalx:(x:ℚ_[2]).valuation=0:=by rw [PadicInt.valuation_coe,padic_unit_valuation x hU];rfl
  have hvalr:((r+1:ℤ_[2]):ℚ_[2]).valuation=1:=by rw [PadicInt.valuation_coe,hk];rfl
  have h4:(4:ℚ_[2]).valuation=2:=by
    rw [show (4:ℚ_[2])=2^2 by ring,Padic.valuation_pow]
    norm_num [Padic.valuation_p]
  have h4n:(4:ℚ_[2])≠0:=by norm_num
  have HD:((r:ℚ_[2])^3+1)=((r+1:ℤ_[2]):ℚ_[2])*(x:ℚ_[2]):=by
    simp [x,PadicInt.coe_add,PadicInt.coe_sub,PadicInt.coe_pow];ring
  apply padic_noncube_valuation
  have Hneg:(-(1:ℚ_[2])).valuation=0:=by
    have HH:=Padic.valuation_pow (-(1:ℚ_[2])) 2
    rw [show (-(1:ℚ_[2]))^2=1 by ring,Padic.valuation_one] at HH
    omega
  rw [HD,show -(((r+1:ℤ_[2]):ℚ_[2])*(x:ℚ_[2])/4)=(-1)*((r+1:ℤ_[2]):ℚ_[2])*(x:ℚ_[2])*(4:ℚ_[2])⁻¹ by ring,
    Padic.valuation_mul (mul_ne_zero (mul_ne_zero (by norm_num) hR) hX) (inv_ne_zero h4n),
    Padic.valuation_mul (mul_ne_zero (by norm_num) hR) hX,Padic.valuation_mul (by norm_num) hR,Padic.valuation_inv,Hneg,hvalr,hvalx,h4]
  decide

#print axioms padic_unit_valuation
#print axioms p2_quadratic_unit
#print axioms padic2_even_cubic
#print axioms padic2_kone_cubic
end D5SmallPrimeValuation
