import D5AtlasRawPhysicalConstantReal
namespace D5AtlasRawAffineRatio
open Polynomial
variable {K:Type}[Field K][CharZero K]
/-- The nonzero quadratic ratio relation from affine plus/minus
    values is algebraic, with a direct nonvanishing proof at a pole. -/
theorem ratio_algebraic (L:IntermediateField ℚ K)(r0 r1 r2 c0 c1 c2:L)
    (hc:c0≠0)(h10:r1-r0≠0)(h20:r2-r0≠0)(z:K)
    (H:(c0:K)*(z+(r1:K))*(z+(r2:K))+
       (c1:K)*(z+(r0:K))*(z+(r2:K))+
       (c2:K)*(z+(r0:K))*(z+(r1:K))=0):
    IsAlgebraic L z:=by
  let f:L[X]:=C c0*(X+C r1)*(X+C r2)+C c1*(X+C r0)*(X+C r2)+C c2*(X+C r0)*(X+C r1)
  refine ⟨f,?_,?_⟩
  · intro E
    have H0:=congrArg (eval (-r0)) E
    have he:f.eval (-r0)=c0*(r1-r0)*(r2-r0):=by
      simp [f];ring
    rw [he,eval_zero] at H0
    exact mul_ne_zero (mul_ne_zero hc h10) h20 H0
  · simpa [f] using H
/-- Actual algebraic pole-clearing identity. The equations are
    P_i Q_i=c_i M with P_i=beta(z+r_i); the weighted relation
    sum lambda_i Q_i=0 yields the exact polynomial relation. -/
theorem ratio_clear (m beta z r0 r1 r2 c0 c1 c2 q0 q1 q2 l0 l1 l2:K)
    (hm:m≠0)
    (h0:beta*(z+r0)*q0=c0*m)(h1:beta*(z+r1)*q1=c1*m)
    (h2:beta*(z+r2)*q2=c2*m)(H:l0*q0+l1*q1+l2*q2=0):
    l0*c0*(z+r1)*(z+r2)+l1*c1*(z+r0)*(z+r2)+l2*c2*(z+r0)*(z+r1)=0:=by
  apply (mul_eq_zero.mp (show m*(l0*c0*(z+r1)*(z+r2)+l1*c1*(z+r0)*(z+r2)+l2*c2*(z+r0)*(z+r1))=0 from ?_)).resolve_left hm
  linear_combination beta*(z+r0)*(z+r1)*(z+r2)*H-l0*(z+r1)*(z+r2)*h0-l1*(z+r0)*(z+r2)*h1-l2*(z+r0)*(z+r1)*h2
#print axioms ratio_algebraic
#print axioms ratio_clear
end D5AtlasRawAffineRatio

