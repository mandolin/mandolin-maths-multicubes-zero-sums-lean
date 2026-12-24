import D5ActualNormLift
import Mathlib.Tactic.ComputeDegree
namespace D5NormCoefficient
open Polynomial D5ResidueCubic
variable {K:Type*}[Field K]

/-- In the ACTUAL cubic quotient, a unit-square root of b(Z−theta)
    cannot have vanishing quadratic coefficient, since no linear
    polynomial squares to a genuine nonconstant linear polynomial. -/
theorem linear_square_impossible (d Z b r a:K)(hb:b≠0)
    (h:(AdjoinRoot.mk (cub d) (C r+C a*X))^2=
      AdjoinRoot.mk (cub d) (C b*(C Z-X))):False:=by
  let g:Polynomial K:=(C r+C a*X)^2-C b*(C Z-X)
  have hzero:AdjoinRoot.mk (cub d) g=0:=by
    simp only [g,map_sub,map_pow,h,sub_self]
  have hdeg:g.natDegree≤2:=by
    unfold g
    compute_degree!
  have hD:(cub d).natDegree=3:=by
    unfold cub
    compute_degree!
  have hm:(cub d).Monic:=monic_X_pow_sub_C d (by decide)
  have hg:g=0:=by
    by_contra hg
    exact (AdjoinRoot.mk_ne_zero_of_natDegree_lt hm hg (hD ▸ Nat.lt_of_le_of_lt hdeg (by decide))) hzero
  have Hexp:g=C (r^2-b*Z)+ C (2*r*a+b)*X+C (a^2)*X^2:=by
    unfold g
    simp only [map_sub,map_mul,map_pow,map_add,map_ofNat]
    ring
  have H2:=congrArg (fun p:Polynomial K=>p.coeff 2) (Hexp.symm.trans hg)
  have ha:a=0:=by
    have H:a^2=0:=by
      simpa only [coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow,coeff_zero,if_true, if_neg (by decide : (2:ℕ)≠0), if_neg (by decide : (2:ℕ)≠1), if_neg (by decide : (1:ℕ)≠2), if_neg (by decide : (2:ℕ)≠1), if_pos rfl, mul_zero, mul_one, zero_add, add_zero] using H2
    by_contra ha
    exact (pow_ne_zero _ ha) H
  have H1:=congrArg (fun p:Polynomial K=>p.coeff 1) (Hexp.symm.trans hg)
  have Hb:b=0:=by
    rw [ha] at H1
    simpa only [coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow,coeff_zero,if_true, if_neg (by decide : (1:ℕ)≠0), if_neg (by decide : (1:ℕ)≠2), if_pos rfl, mul_zero, mul_one, zero_pow (by decide : 2≠0), zero_add, add_zero] using H1
  exact hb Hb

theorem actual_root_quadratic_nonzero (d Z b r a e:K)(hb:b≠0)
    (h:(AdjoinRoot.mk (cub d) (C r+C a*X+C e*X^2))^2=
      AdjoinRoot.mk (cub d) (C b*(C Z-X))):e≠0:=by
  intro he
  subst e
  simp at h
  exact linear_square_impossible d Z b r a hb h

/-- Once f_2≠0, choose g=theta, giving Δ=f_2*1−0*f_1 a unit. -/
theorem delta_unit_with_theta (a e:K)(he:e≠0):
    e*(1:K)-0*a≠0:=by simpa using he

#print axioms linear_square_impossible
#print axioms actual_root_quadratic_nonzero
#print axioms delta_unit_with_theta
end D5NormCoefficient
