import D5PadicCubicUnitNorm
namespace D5CayleyNorm
variable {R:Type*}[CommRing R]

/-- Actual Cayley numerator pair, with the original (single) norm
    preserved after the common denominator. Valid in any ring,
    including a non-reduced finite étale residue quotient. -/
theorem cayley_pair_identity (A r s L:R):
    ((1-A*L^2)*r-2*A*L*s)^2+A*((1-A*L^2)*s+2*L*r)^2=
      (1+A*L^2)^2*(r^2+A*s^2):=by ring

theorem cayley_pair_unit (A r s L:R)(D:Rˣ)(hD:(D:R)=1+A*L^2):
    let r':=((D⁻¹:Rˣ):R)*((1-A*L^2)*r-2*A*L*s)
    let s':=((D⁻¹:Rˣ):R)*((1-A*L^2)*s+2*L*r)
    r'^2+A*s'^2=r^2+A*s^2:=by
  let R0:=(1-A*L^2)*r-2*A*L*s
  let S0:=(1-A*L^2)*s+2*L*r
  change (((D⁻¹:Rˣ):R)*R0)^2+A*(((D⁻¹:Rˣ):R)*S0)^2=_
  calc
    _=((D⁻¹:Rˣ):R)^2*(R0^2+A*S0^2):=by ring
    _=((D⁻¹:Rˣ):R)^2*(1+A*L^2)^2*(r^2+A*s^2):=by unfold R0 S0;rw [cayley_pair_identity];ring
    _=_:=by rw [←hD,←mul_pow,Units.inv_mul,one_pow,one_mul]

/-- The residue torus parameter L is genuinely invertible on every
    nontrivial ratio except -1, with precise inverse. -/
theorem cayley_ratio_inverse {K:Type*}[Field K](j t:K)
    (hj:j≠0)(ht:t≠ -1)(h2:(2:K)≠0):
    let L:=(t-1)/(j*(t+1))
    1-j*L≠0 ∧ (1+j*L)/(1-j*L)=t:=by
  let L:=(t-1)/(j*(t+1))
  have hT:t+1≠0:=by
    intro h
    exact ht (eq_neg_of_add_eq_zero_left h)
  have H1:1-j*L=2/(t+1):=by unfold L;field_simp;ring
  have H2:1+j*L=2*t/(t+1):=by unfold L;field_simp;ring
  refine ⟨by rw [H1]; exact div_ne_zero h2 hT,?_⟩
  rw [H1,H2]
  field_simp

#print axioms cayley_pair_identity
#print axioms cayley_pair_unit
#print axioms cayley_ratio_inverse
end D5CayleyNorm
