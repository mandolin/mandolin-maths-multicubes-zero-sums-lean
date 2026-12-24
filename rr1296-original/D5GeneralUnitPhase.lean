import D5PadicCubicUnitNorm
namespace D5GeneralUnitPhase
open D5NormPhaseMatrix
variable {K:Type*}[Field K]

/-- For ANY residue quadratic norm-one element, one of the two signs
    gives a unit phase. No assumption u=0 or split quadratic case. -/
theorem residue_general_phase (t h u v a b e z:K)
    (hN:t^2+u*v*h^2=1)(h2:(2:K)≠0)(hD:e*b-z*a≠0):
    ∃ sigma:K,(sigma=1∨sigma= -1) ∧
      let T:=1+sigma*t
      let H:=-sigma*h
      let m:=T^2+u*v*H^2
      m≠0 ∧ (T*e-u*H*z)*(T*b+v*H*a)-(T*z+v*H*e)*(T*a-u*H*b)≠0:=by
  by_cases Ht:1+t=0
  · have ht:t= -1:=eq_neg_of_add_eq_zero_left (by rwa [add_comm] at Ht)
    have Hm:(1+(-1:K)*t)^2+u*v*(-(-1:K)*h)^2=2*(1-t):=by linear_combination hN
    have Hm0:(1+(-1:K)*t)^2+u*v*(-(-1:K)*h)^2≠0:=by
      rw [Hm,ht]
      have H:1-(-1:K)=2:=by ring
      rw [H]
      exact mul_ne_zero h2 h2
    refine ⟨-1,Or.inr rfl,Hm0,?_⟩
    rw [actual_delta_phase]
    exact mul_ne_zero Hm0 hD
  · have Hm:(1+t)^2+u*v*(-h)^2=2*(1+t):=by linear_combination hN
    have Hm0:(1+t)^2+u*v*(-h)^2≠0:=by rw [Hm];exact mul_ne_zero h2 Ht
    refine ⟨1,Or.inl rfl,?_,?_⟩
    · simpa only [one_mul,neg_mul,neg_one_mul] using Hm0
    · rw [actual_delta_phase]
      simpa only [one_mul,neg_mul,neg_one_mul] using mul_ne_zero Hm0 hD

#print axioms residue_general_phase
end D5GeneralUnitPhase
