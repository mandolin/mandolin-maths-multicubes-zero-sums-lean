import D5ActualNormDelta
namespace D5NormPhaseMatrix
variable {R:Type*}[CommRing R]

/-- Multiplication of the true basis V*f+j*g by lambda=t+j*h
    has determinant t²+UVh² on the two coefficient rows. -/
theorem actual_delta_phase (U V t h a b e s:R):
    (t*e-U*h*s)*(t*b+V*h*a)-(t*s+V*h*e)*(t*a-U*h*b)=
      (t^2+U*V*h^2)*(e*b-s*a):=by ring

/-- Actual phase lambda=1+bar eta, eta norm one. The exact equality
    eta lambda=bar lambda in the 1,j coordinates. -/
theorem phase_conjugate_identity (U V t h:R)(hN:t^2+U*V*h^2=1):
    t*(1+t)-U*V*h*(-h)=1+t ∧
    t*(-h)+h*(1+t)=h:=by
  constructor
  · linear_combination hN
  · ring

/-- With U=0 mod p and eta norm one, the sign of eta can make its
    scalar coordinate exactly 1; lambda then has scalar 2. -/
theorem residue_sign_choice {K:Type*}[Field K](t h u v:K)
    (hu:u=0)(hN:t^2+u*v*h^2=1)(h2:(2:K)≠0):
    ∃ s:K,(s=1∨s= -1) ∧ s*t=1 ∧
      (1+s*t)^2+u*v*(-s*h)^2≠0:=by
  have ht:t^2=1:=by simpa [hu] using hN
  have H:(t-1)*(t+1)=0:=by
    calc _=t^2-1:=by ring
         _=0:=by rw [ht,sub_self]
  rcases mul_eq_zero.mp H with H|H
  · have ht1:t=1:=sub_eq_zero.mp H
    refine ⟨1,Or.inl rfl,by simp [ht1],?_⟩
    rw [ht1,one_mul,hu,zero_mul,zero_mul,add_zero]
    exact pow_ne_zero _ (by convert h2 using 1; ring)
  · have htm:t= -1:=eq_neg_of_add_eq_zero_left H
    refine ⟨-1,Or.inr rfl,by simp [htm],?_⟩
    rw [htm,neg_mul_neg,one_mul,hu,zero_mul,zero_mul,add_zero]
    exact pow_ne_zero _ (by convert h2 using 1; ring)

/-- The same single sign makes both the phase determinant and the
    transformed original coefficient Delta nonzero in the residue field. -/
theorem residue_common_phase_delta {K:Type*}[Field K]
    (t h u v a b e z:K)(hu:u=0)(hN:t^2+u*v*h^2=1)
    (h2:(2:K)≠0)(hD:e*b-z*a≠0):
    ∃ s:K,(s=1∨s= -1) ∧
      let T:=1+s*t
      let H:=-s*h
      T^2+u*v*H^2≠0 ∧
      (T*e-u*H*z)*(T*b+v*H*a)-(T*z+v*H*e)*(T*a-u*H*b)≠0 :=by
  obtain ⟨s,hs,ht,hm⟩:=residue_sign_choice t h u v hu hN h2
  refine ⟨s,hs,hm,?_⟩
  rw [actual_delta_phase]
  exact mul_ne_zero hm hD

#print axioms actual_delta_phase
#print axioms phase_conjugate_identity
#print axioms residue_sign_choice
#print axioms residue_common_phase_delta
end D5NormPhaseMatrix
