import D5CompanionNormTower
namespace D5CompanionRemaining
open D5CompanionNormTower
variable {K:Type*}[Field K]

theorem norm_division (A h k R I n v:K)(hn:n≠0)(hN:R^2+A*I^2=n)(hH:h^2+A*k^2=v*n):
    ∃ x y:K,x^2+A*y^2=v:=by
  refine ⟨(h*R+A*k*I)/n,(k*R-h*I)/n,?_⟩
  field_simp
  linear_combination n*hH+(h^2+A*k^2)*hN

/-- The one remaining linear component is forced by the same total
    conic and actual companion component. Its quadratic norm solution
    is obtained by dividing the two actual norm pairs. -/
theorem remaining_linear (α A C0 Z h k a b c e:K)
    (hc:C0≠0)(hz:Z^3-α^3≠0)
    (hH:h^2+A*k^2=C0*(Z^3-α^3))
    (h0:a^2-α^2*b^2+A*(c^2-α^2*e^2)=C0*Z)
    (h1:2*a*b-α*b^2+A*(2*c*e-α*e^2)= -C0):
    ∃ x y:K,x^2+A*y^2=C0*(Z-α):=by
  let R:=compN α a b-A*compN α c e
  let I:=2*a*c-α*(a*e+b*c)+2*α^2*b*e
  let n:=R^2+A*I^2
  have Hn:n=compN α (C0*Z) (-C0):=by
    have H:=comp_tower α A a b c e
    rw [h0,h1] at H
    exact H.symm
  have HT:(C0*(Z-α))*n=C0^3*(Z^3-α^3):=by rw [Hn,linear_comp_total]
  have hn:n≠0:=by
    intro H
    rw [H,mul_zero] at HT
    exact mul_ne_zero (pow_ne_zero _ hc) hz HT.symm
  have HT':(C0*h)^2+A*(C0*k)^2=C0*(Z-α)*n:=by
    rw [show (C0*h)^2+A*(C0*k)^2=C0^2*(h^2+A*k^2) by ring,hH,HT]
    ring
  exact norm_division A (C0*h) (C0*k) R I n (C0*(Z-α)) hn rfl HT'

#print axioms remaining_linear
end D5CompanionRemaining

