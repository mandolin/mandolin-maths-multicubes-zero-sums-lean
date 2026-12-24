import D5SmallPrimeValuation
namespace D5TwoK2Actual
open Polynomial D5SmallPrimeValuation D5SmallPrimeCubic

/-- The k=2 branch of fivetest at p=2: actual integral quadratic polynomial
    for t=(1+j)/2 and its residue irreducibility, plus actual integral
    normalized cubic d and its separable residue. -/
theorem mod2_unit_eq_one (x:ZMod 2)(h:x≠0):x=1:=by revert x;decide

theorem two_k2_actual [Fact (Nat.Prime 2)] (r:ℤ_[2])
    (hr:(r+1).valuation=2)(hN:r+1≠0):
    ∃ u d:ℤ_[2],IsUnit u ∧ IsUnit d ∧ (4:ℤ_[2])*u=r+1 ∧
      (4:ℤ_[2])*d= -(r^3+1) ∧
      Irreducible ((X^2-X+C u:Polynomial ℤ_[2]).map PadicInt.toZMod) ∧
      ((X^3-C d:Polynomial ℤ_[2]).map PadicInt.toZMod).Separable ∧
      (∀ t:ℚ_[2],t^2-t+(u:ℚ_[2])=0↔(2*t-1)^2= -(r:ℚ_[2])):=by
  let u:ℤ_[2]:=PadicInt.unitCoeff hN
  have hu:IsUnit u:=Units.isUnit _
  have H:=PadicInt.unitCoeff_spec hN
  rw [hr] at H
  have hu4:(4:ℤ_[2])*u=r+1:=by
    change r+1=u*((2:ℤ_[2])^2) at H
    linear_combination -H
  let d:= -u*(r^2-r+1)
  have hd:IsUnit d:=hu.neg.mul (p2_quadratic_unit r)
  have hd4:(4:ℤ_[2])*d= -(r^3+1):=by
    unfold d
    linear_combination -(r^2-r+1)*hu4
  have hu0:PadicInt.toZMod u≠0:=isUnit_iff_ne_zero.mp (hu.map _)
  have hu1:PadicInt.toZMod u=1:=by
    exact mod2_unit_eq_one _ hu0
  have hd0:PadicInt.toZMod d≠0:=isUnit_iff_ne_zero.mp (hd.map _)
  have hI:Irreducible (X^2-X+C (1:ZMod 2)):=by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have H:(X^2-X+C (1:ZMod 2)).natDegree=2:=by compute_degree!
      rw [H];decide
    · intro x
      change ¬(X^2-X+C (1:ZMod 2)).eval x=0
      simp only [eval_add,eval_sub,eval_pow,eval_X,eval_C]
      exact D5SmallPrimeValuation.mod2_quadratic_unit x
  refine ⟨u,d,hu,hd,hu4,hd4,?_,?_,?_⟩
  · simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,hu1]
    exact hI
  · simp only [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
    apply separable_X_pow_sub_C
    · change (3:ZMod 2)≠0
      change ¬((3:ℕ):ZMod 2)=0
      rw [ZMod.natCast_eq_zero_iff];decide
    · exact hd0
  · intro t
    have H:(4:ℚ_[2])*(u:ℚ_[2])=(r:ℚ_[2])+1:=by
      change (4:ℚ_[2])*PadicInt.Coe.ringHom u=PadicInt.Coe.ringHom r+1
      simpa only [map_mul,map_add,map_one,map_ofNat] using congrArg (PadicInt.Coe.ringHom (p:=2)) hu4
    constructor
    · intro h
      linear_combination 4*h-H
    · intro h
      apply mul_left_cancel₀ (show (4:ℚ_[2])≠0 by norm_num)
      linear_combination h+H

#print axioms two_k2_actual
end D5TwoK2Actual
