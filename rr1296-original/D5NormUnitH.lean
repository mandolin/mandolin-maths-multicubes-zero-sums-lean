import D5NormPhaseMatrix
namespace D5NormUnitH
open Polynomial D5ResidueCubic
variable {K:Type*}[Field K]

/-- At every irreducible factor a unit square of b(Z-theta) rules out
    Z as a root of the cubic. This uses the original degree-one factor. -/
theorem actual_factor_unit_no_root (d Z b:K)
    (h:∀ q:Polynomial K,Irreducible q→q.Monic→q∣cub d→
      ∃ r:AdjoinRoot q,IsUnit r ∧ r^2=AdjoinRoot.mk q (C b*(C Z-X))):
    Z^3-d≠0:=by
  intro hZ
  let q:Polynomial K:=X-C Z
  have hm:q.Monic:=monic_X_sub_C Z
  have hi:Irreducible q:=irreducible_X_sub_C Z
  have hdiv:q∣cub d:=by
    refine ⟨X^2+C Z*X+C (Z^2),?_⟩
    have hh:Z^3=d:=sub_eq_zero.mp hZ
    simp only [cub,q,←hh,map_pow]
    ring
  obtain ⟨r,hu,hr⟩:=h q hi hm hdiv
  have hz:AdjoinRoot.mk q (C b*(C Z-X))=0:=by
    apply AdjoinRoot.mk_eq_zero.mpr
    refine ⟨-C b,?_⟩
    unfold q
    ring
  rw [hz] at hr
  have H:=hu.pow 2
  rw [hr] at H
  letI : Fact (Irreducible q):=⟨hi⟩
  exact not_isUnit_zero H

/-- Same W conic, at a place with U vanishing, V/c scalar units.
    The actual H scalar norm remains a unit, since Y is nonzero. -/
theorem actual_H_unit_at_U_zero (U V X Y Z d c:K)
    (hU:U=0)(hV:V≠0)(hc:c≠0)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))(hZ:Z^3-d≠0):
    Y≠0 ∧ (V*Y)^2+U*V*X^2≠0:=by
  have hY:Y≠0:=by
    intro hy
    rw [hy,hU,zero_pow (by decide:2≠0),mul_zero,zero_mul,add_zero] at hC
    exact (mul_ne_zero hc hZ) hC.symm
  refine ⟨hY,?_⟩
  rw [hU,zero_mul,zero_mul,add_zero]
  exact pow_ne_zero _ (mul_ne_zero hV hY)

#print axioms actual_factor_unit_no_root
#print axioms actual_H_unit_at_U_zero
end D5NormUnitH
