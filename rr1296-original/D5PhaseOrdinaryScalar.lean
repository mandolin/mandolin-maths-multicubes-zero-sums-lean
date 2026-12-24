import D5Hilbert90Cubic
namespace D5PhaseOrdinaryScalar
open QuadraticAlgebra
variable {K:Type*}[Field K]

/-- §3 exact same-target local phase compatibility removes quadratic
    ambiguity: bar x / lambda is an ordinary nonzero base scalar.
    A ratio of separately selected targets would not satisfy h. -/
theorem ordinary_R (A:K)(L x:QuadraticAlgebra K (-A) 0)
    (h2:(2:K)≠0)(hL:IsUnit L)(hx:IsUnit x)
    (h:L*x=star L*star x):
    ∃ R:K,R≠0 ∧ star x=(QuadraticAlgebra.C R)*L:=by
  let Q:=QuadraticAlgebra K (-A) 0
  let k:Q:=((hL.unit⁻¹:Qˣ):Q)
  have hk:k*L=1:=by
    calc
      _=k*(hL.unit:Q):=congrArg (fun y:Q=>k*y) hL.unit_spec.symm
      _=1:=Units.inv_mul _
  have hks:star L*star k=1:=by
    calc
      _=star (k*L):=(star_mul k L).symm
      _=1:=by rw [hk,star_one]
  let z:=star x*k
  have zstar:star z=z:=by
    apply (hL.mul (hL.star)).mul_left_cancel
    calc
      _=L*x*(star L*star k):=by unfold z;rw [star_mul,star_star];ring
      _=L*x:=by rw [hks,mul_one]
      _=star L*star x:=h
      _=(star L*star x)*(k*L):=by rw [hk,mul_one]
      _=_:=by unfold z;ring
  have hi: -z.im=z.im:=by simpa only [im_star] using congrArg QuadraticAlgebra.im zstar
  have hI:z.im=0:=by
    apply (mul_left_cancel₀ h2)
    linear_combination -hi
  have hz:z=QuadraticAlgebra.C z.re:=by
    ext
    · simp only [re_C]
    · rw [im_C,hI]
  have hzu:IsUnit z:=(hx.star).mul (Units.isUnit _)
  have hR:z.re≠0:=by
    intro H
    have HE:z=0:=by rw [hz,H];rfl
    exact hzu.ne_zero HE
  refine ⟨z.re,hR,?_⟩
  calc
    _=z*L:=by unfold z;rw [mul_assoc,hk,mul_one]
    _=_:=congrArg (fun q:Q=>q*L) hz

/-- Cross-multiplied cubic determinant synchronization gives exactly
    the hypothesis of ordinary_R, without dividing by β or any
    possibly nonunit integral H. Cancellation occurs over Q_p. -/
theorem ordinary_R_from_cubes (A:K)(L x:QuadraticAlgebra K (-A) 0)
    (h2:(2:K)≠0)(hL:IsUnit L)(hx:IsUnit x)
    (h:L^3*x=(L*star L)*L*star x):
    ∃ R:K,R≠0 ∧ star x=(QuadraticAlgebra.C R)*L:=by
  apply ordinary_R A L x h2 hL hx
  apply (hL.pow 2).mul_left_cancel
  linear_combination h

#print axioms ordinary_R
#print axioms ordinary_R_from_cubes
end D5PhaseOrdinaryScalar
