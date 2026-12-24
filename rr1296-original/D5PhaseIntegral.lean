import D5NormDivisibility
namespace D5PhaseIntegral
variable {R:Type*}[CommRing R]

/-- Exact integral eta after the common V cancellation. Denominator is
    the unit c*(Y²+UV X²), not an uncontrolled extra scale. -/
theorem integral_phase_pair (k A B Y X c:R)(D:Rˣ)
    (hD:(D:R)=c*(Y^2+k*X^2)):
    ∃ t h:R,c*(Y*t-k*X*h)=A ∧ c*(Y*h+X*t)=B :=by
  let n:R:=((D⁻¹:Rˣ):R)
  have H:c*(Y^2+k*X^2)*n=1:=by
    rw [←hD]
    exact Units.mul_inv D
  refine ⟨n*(A*Y+k*B*X),n*(B*Y-A*X),?_,?_⟩
  · linear_combination A*H
  · linear_combination B*H

/-- Same eta's norm one follows from the normalized cubic norm of
    the SAME W, using only unit cancellation. -/
theorem integral_phase_norm_one (k A B Y X c t h:R)(D:Rˣ)
    (hD:(D:R)=c*(Y^2+k*X^2))
    (h1:c*(Y*t-k*X*h)=A)(h2:c*(Y*h+X*t)=B)
    (hN:A^2+k*B^2=c^2*(Y^2+k*X^2)):
    t^2+k*h^2=1:=by
  have H:c^2*(Y^2+k*X^2)*(t^2+k*h^2)=A^2+k*B^2:=by
    rw [←h1,←h2]
    ring
  rw [hN] at H
  have Hu:IsUnit (c^2*(Y^2+k*X^2)):=by
    have HD:IsUnit (c*(Y^2+k*X^2)):=hD ▸ D.isUnit
    have hc:IsUnit c:=isUnit_of_mul_isUnit_left HD
    simpa [pow_two,mul_assoc] using hc.mul HD
  apply Hu.mul_left_cancel
  simpa using H

#print axioms integral_phase_pair
#print axioms integral_phase_norm_one
end D5PhaseIntegral
