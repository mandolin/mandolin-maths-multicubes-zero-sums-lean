import D5PadicFullUPhase
namespace D5PhaseSwap
open D5NormDivisibility QuadraticAlgebra D5QuadraticCubicNorm
variable {R:Type*}[CommRing R][IsDomain R]

/-- The exchanged p|V branch carries a conjugation and a minus sign
    in the cubic norm phase. This uses only cancellation of the true
    nonzero U, never assumes the quadratic algebra is a domain. -/
theorem swap_cubic_phase (d U V c X Y m T H r a e g b s:R)
    (hu:U≠0)
    (h:N (QuadraticAlgebra.C d : QuadraticAlgebra R (-V*U) 0)
      ⟨U*g,r⟩ ⟨U*b,a⟩ ⟨U*s,e⟩ =
      (QuadraticAlgebra.C (c*U):QuadraticAlgebra R (-V*U) 0) *
        ⟨U*X,Y⟩ * (QuadraticAlgebra.C m:QuadraticAlgebra R (-V*U) 0)* ⟨T,H⟩):
    N (QuadraticAlgebra.C d : QuadraticAlgebra R (-U*V) 0)
      ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩ =
      (QuadraticAlgebra.C (c*V):QuadraticAlgebra R (-U*V) 0) *
        ⟨V*Y,X⟩ * (QuadraticAlgebra.C m:QuadraticAlgebra R (-U*V) 0)* ⟨-T,H⟩ :=by
  rw [actual_N_Q] at h ⊢
  have hr:=congrArg QuadraticAlgebra.re h
  have hi:=congrArg QuadraticAlgebra.im h
  simp only [re_mul,im_mul,re_C,im_C] at hr hi
  have hNR: NR U V d r a e g b s= -c*m*(U*X*H+Y*T):=by
    apply mul_left_cancel₀ hu
    unfold NR NI at *
    linear_combination -hi
  have hNI: NI U V d r a e g b s= -c*m*(X*T-V*Y*H):=by
    apply mul_left_cancel₀ (pow_ne_zero 2 hu)
    unfold NR NI at *
    linear_combination -hr
  rw [hNR,hNI]
  ext <;> simp [re_mul,im_mul,re_C,im_C] <;> ring

#print axioms swap_cubic_phase
end D5PhaseSwap
