import D5PadicDZeroSplit
import Mathlib.Algebra.Polynomial.SpecificDegree
namespace D5SmallPrimeCubic
open Polynomial
variable {K:Type*}[Field K]

theorem cubic_irred_of_noncube (d:K)(h:∀ x:K,x^3≠d):
    Irreducible (X^3-C d):=by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have H:(X^3-C d:Polynomial K).natDegree=3:=by compute_degree!
    rw [H];decide
  · intro x
    change ¬(X^3-C d:Polynomial K).eval x=0
    simp only [eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
    exact h x

/-- The exact modulus-nine finite obstruction used in §40 fivetest. -/
theorem mod9_cubic_not (r d x:ZMod 9)(hr:r^3≠ -1)(hd:4*d+r^3+1=0):
    x^3≠d:=by revert r d x;decide

theorem mod9_r_cube_neg (r:ZMod 9):
    r^3= -1→(r.cast:ZMod 3)= -1:=by revert r;decide

variable {p:ℕ}[Fact p.Prime]

/-- Cubic irreducibility in the actual p-adic field from nonmultiple
    of 3 valuation. In particular v₂(d)=−2 or −1. -/
theorem padic_noncube_valuation (d:ℚ_[p])(h:d.valuation % 3≠0):
    Irreducible (X^3-C d:Polynomial ℚ_[p]):=by
  apply cubic_irred_of_noncube
  intro x hx
  have H:=congrArg Padic.valuation hx
  rw [Padic.valuation_pow] at H
  omega

/-- A p-adic cube root of an integral d must itself be integral. -/
theorem integral_cube_root (d:ℤ_[p])(x:ℚ_[p])(hx:x^3=(d:ℚ_[p])):
    ∃ y:ℤ_[p],y^3=d:=by
  have H:‖x‖^3≤1:=by
    rw [←norm_pow,hx]
    exact d.property
  have h:‖x‖≤1:=by
    by_contra! hn
    exact (not_lt_of_ge H) (one_lt_pow₀ hn (by decide))
  let y:ℤ_[p]:=⟨x,h⟩
  refine ⟨y,Subtype.coe_injective ?_⟩
  change x^3=(d:ℚ_[p])
  exact hx

/-- At p=3 with normalized r integral, if its cube is not −1 mod9,
    the actual original cubic over Q₃ is irreducible, not merely a
    modular irreducibility assertion. -/
theorem padic3_cubic_no_root [Fact (Nat.Prime 3)] (r d:ℤ_[3])
    (hr:(PadicInt.toZModPow 2 r)^3≠ -1)(hd:4*d+r^3+1=0):
    Irreducible (X^3-C (d:ℚ_[3])):=by
  apply cubic_irred_of_noncube
  intro x hx
  obtain ⟨y,hy⟩:=integral_cube_root d x hx
  let rho:=PadicInt.toZModPow (p:=3) 2
  have HD:4*rho d+(rho r)^3+1=0:=by
    simpa only [map_add,map_mul,map_pow,map_ofNat,map_one,map_zero] using congrArg rho hd
  have H:=congrArg rho hy
  rw [map_pow] at H
  exact mod9_cubic_not (rho r) (rho d) (rho y) hr HD H

#print axioms cubic_irred_of_noncube
#print axioms mod9_cubic_not
#print axioms mod9_r_cube_neg
#print axioms padic_noncube_valuation
#print axioms integral_cube_root
#print axioms padic3_cubic_no_root
end D5SmallPrimeCubic
