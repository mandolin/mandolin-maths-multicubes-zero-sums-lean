import D5NormCoeffExact
namespace D5ActualEtaExists
open D5NormDivisibility D5ActualEtaNorm D5NormCoeffExact D5PhaseIntegral
open QuadraticAlgebra
variable {R:Type*}[CommRing R][IsDomain R]

/-- The same target W's actual local norm identity gives a single
    integral norm-one eta, after removing exactly the common V factor.
    No separate assumption of eta integrality or norm-one. -/
theorem actual_eta_exists (U V d c Z X Y r a e g b s:R)
    (hV:V≠0)
    (hW:AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)))
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (D:Rˣ)(hD:(D:R)=c*((V*Y)^2+U*V*X^2)):
    ∃ t h:R,t^2+U*V*h^2=1 ∧
      c*((V*Y)*t-U*V*X*h)=V*NR U V d r a e g b s ∧
      c*((V*Y)*h+X*t)=NI U V d r a e g b s ∧
      let Q:=QuadraticAlgebra R (-U*V) 0
      N (QuadraticAlgebra.C d:Q) ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩ =
        (QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*⟨t,h⟩ :=by
  obtain ⟨h0,h1,h2⟩:=actual_norm_coeffs d V U c Z r a e g b s hW
  have HN:=actual_normalized_norm U V d c Z X Y r a e g b s hV h0 h1 h2 hC
  obtain ⟨t,h,ht,hh⟩:=integral_phase_pair (U*V) (V*NR U V d r a e g b s)
    (NI U V d r a e g b s) (V*Y) X c D hD
  have hn:=integral_phase_norm_one (U*V) (V*NR U V d r a e g b s)
    (NI U V d r a e g b s) (V*Y) X c t h D hD ht hh HN
  refine ⟨t,h,hn,ht,hh,?_⟩
  change N (QuadraticAlgebra.C d:QuadraticAlgebra R (-U*V) 0) ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩ =
    (QuadraticAlgebra.C (c*V):QuadraticAlgebra R (-U*V) 0)*⟨V*Y,X⟩*⟨t,h⟩
  rw [D5QuadraticCubicNorm.actual_N_Q]
  ext
  · simp [re_mul,im_mul]
    linear_combination -(V*ht)
  · simp [re_mul,im_mul]
    linear_combination -(V*hh)

#print axioms actual_eta_exists
end D5ActualEtaExists
