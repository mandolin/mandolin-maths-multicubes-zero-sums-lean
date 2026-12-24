import D5PadicEtaDelta
namespace D5ActualPhase
open QuadraticAlgebra D5NormDivisibility D5NormPhaseMatrix
variable {R:Type*}[CommRing R]

theorem N_scale (d k a b c:R):
    N d (k*a) (k*b) (k*c)=k^3*N d a b c:=by
  unfold N
  ring

/-- Actual coefficient change on multiplying V*f+j*g by
    sigma*lambda, not a formal division. -/
theorem actual_phase_mul (U V T H f g sigma:R):
    (QuadraticAlgebra.C sigma:QuadraticAlgebra R (-U*V) 0)*⟨T,H⟩*⟨V*f,g⟩=
      ⟨V*(sigma*(T*f-U*H*g)),sigma*(T*g+V*H*f)⟩ :=by
  ext <;> simp [re_mul,im_mul] <;> ring

theorem actual_phase_norm_pair (U V T H f g sigma:R)(hs:sigma^2=1):
    V*(sigma*(T*f-U*H*g))^2+U*(sigma*(T*g+V*H*f))^2=
      (T^2+U*V*H^2)*(V*f^2+U*g^2):=by
  linear_combination ((T^2+U*V*H^2)*(V*f^2+U*g^2))*hs

/-- In the actual quadratic algebra, a single signed eta of norm
    one gives lambda=1+bar(signed eta), followed by exactly the
    required cubic norm phase cVH*m*lambda. -/
theorem actual_cubic_phase (U V d c Y X r a e g b s t h sigma:R)
    (hs:sigma=1∨sigma= -1)(hn:t^2+U*V*h^2=1)
    (hN:let Q:=QuadraticAlgebra R (-U*V) 0
      N (QuadraticAlgebra.C d:Q) ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩=
        (QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*⟨t,h⟩):
    let Q:=QuadraticAlgebra R (-U*V) 0
    let T:=1+sigma*t
    let H:= -sigma*h
    let m:=T^2+U*V*H^2
    N (QuadraticAlgebra.C d:Q) ⟨V*(sigma*(T*r-U*H*g)),sigma*(T*g+V*H*r)⟩
       ⟨V*(sigma*(T*a-U*H*b)),sigma*(T*b+V*H*a)⟩
       ⟨V*(sigma*(T*e-U*H*s)),sigma*(T*s+V*H*e)⟩=
       (QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*(QuadraticAlgebra.C m:Q)*⟨T,H⟩:=by
  let Q:=QuadraticAlgebra R (-U*V) 0
  let eta:Q:=⟨t,h⟩
  let S:Q:=QuadraticAlgebra.C sigma
  let T:R:=1+sigma*t
  let H:R:= -sigma*h
  let lam:Q:=⟨T,H⟩
  let m:R:=T^2+U*V*H^2
  have hs2:sigma^2=1:=by rcases hs with h | h <;> simp [h]
  have hsQ:S^3=S:=by
    rcases hs with hs | hs <;> simp [S,hs] <;> ring
  have hE:lam*(S*eta)=star lam:=by
    have H1:(⟨1+sigma*t,-sigma*h⟩:QuadraticAlgebra R (-U*V) 0)*
        (QuadraticAlgebra.C sigma*⟨t,h⟩)=star ⟨1+sigma*t,-sigma*h⟩:=by
      ext <;> simp [re_mul,im_mul,re_star,im_star] <;>
        try ring <;> linear_combination hn+(t^2+U*V*h^2)*hs2
    exact H1
  have hM:lam*star lam=QuadraticAlgebra.C m:=by
    have H1:(⟨T,H⟩:QuadraticAlgebra R (-U*V) 0)*star ⟨T,H⟩=
        QuadraticAlgebra.C (T^2+U*V*H^2):=by
      ext <;> simp [re_mul,im_mul,re_star,im_star,pow_two] <;> ring
    exact H1
  change N (QuadraticAlgebra.C d:Q)
    ⟨V*(sigma*(T*r-U*H*g)),sigma*(T*g+V*H*r)⟩
    ⟨V*(sigma*(T*a-U*H*b)),sigma*(T*b+V*H*a)⟩
    ⟨V*(sigma*(T*e-U*H*s)),sigma*(T*s+V*H*e)⟩ =
    (QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*(QuadraticAlgebra.C m:Q)*lam
  rw [←actual_phase_mul U V T H r g sigma,←actual_phase_mul U V T H a b sigma,
    ←actual_phase_mul U V T H e s sigma]
  change N (QuadraticAlgebra.C d:Q) ((S*lam)*⟨V*r,g⟩) ((S*lam)*⟨V*a,b⟩)
    ((S*lam)*⟨V*e,s⟩)=_
  rw [N_scale,hN,mul_pow,hsQ]
  calc
    _=(QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*lam^2*(lam*(S*eta)):=by ring
    _=(QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*(QuadraticAlgebra.C m:Q)*lam:=by
      rw [hE,←hM]
      ring

#print axioms N_scale
#print axioms actual_phase_mul
#print axioms actual_phase_norm_pair
#print axioms actual_cubic_phase
end D5ActualPhase
