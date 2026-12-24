import D5RayActualSignedBinding
namespace D5RayActualProduct
open Polynomial D5RayActualSignedBinding
variable {K:Type*}[Field K][CharZero K]
/-- Exact factorization of the actual cubic in the three distinct
roots. Uses only monic degree cancellation and genuine root counting. -/
theorem cubic_factor (τ:Fin 3→K)(hτ:Function.Injective τ)
    (hroot:∀i,(τ i)^3= -1/4):
    (X^3+C (1/4:K):K[X])=(X-C (τ 0))*(X-C (τ 1))*(X-C (τ 2)):=by
  classical
  let Q:K[X]:=X^3+C (1/4:K)-(X-C (τ 0))*(X-C (τ 1))*(X-C (τ 2))
  have hd:Q.natDegree≤2:=by
    have H:Q=C (τ 0+τ 1+τ 2)*X^2-C (τ 0*τ 1+τ 0*τ 2+τ 1*τ 2)*X+C (1/4+τ 0*τ 1*τ 2):=by
      unfold Q
      simp only [map_add,map_mul]
      ring
    rw [H]
    compute_degree!
  have hQ:Q=0:=by
    by_contra hn
    have H(i:Fin 3):τ i∈Q.roots:=by
      apply (mem_roots hn).2
      change eval _ _=0
      fin_cases i <;> simp [Q,hroot _ ,div_eq_mul_inv]
    have hs:Finset.univ.image τ⊆Q.roots.toFinset:=by
      intro x hx
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr (H i)
    have hle:=Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ hτ,Finset.card_univ] at hle
    norm_num at hle
    have hm:=Multiset.toFinset_card_le (m:=Q.roots)
    have hr:=card_roots' Q
    omega
  exact sub_eq_zero.mp hQ
/-- Actual product of the three conjugate values, not an abstract
unspecified element of the cubic norm group. -/
theorem cubic_product (τ:Fin 3→K)(hτ:Function.Injective τ)
    (hroot:∀i,(τ i)^3= -1/4)(s:K):
    (s-τ 0)*(s-τ 1)*(s-τ 2)=s^3+1/4:=by
  have H:=congrArg (eval s) (cubic_factor τ hτ hroot)
  simpa using H.symm
variable {E:Type*}[Field E][CharZero E][Algebra E K]
/-- The actual square-class premise of §40, in the genuine quadratic
field E=Q(sqrt Δ), makes the product of the three square roots an
E-scalar; the sign ± does not create another extension. -/
theorem product_in_base (τ ρ:Fin 3→K)(hτ:Function.Injective τ)
    (hroot:∀i,(τ i)^3= -1/4)(c s D t r:E)
    (hρ:∀i,(ρ i)^2=(algebraMap E K c)*(algebraMap E K s-τ i))
    (hsq:c^3*(s^3+1/4)=D*t^2)(hr:r^2=D):
    (ρ 0*ρ 1*ρ 2)=algebraMap E K (r*t)∨
    (ρ 0*ρ 1*ρ 2)=algebraMap E K (-(r*t)):=by
  let φ:=algebraMap E K
  have H:(ρ 0*ρ 1*ρ 2)^2=(φ (r*t))^2:=by
    simp only [mul_pow,hρ]
    calc
      _=(φ c)^3*((φ s-τ 0)*(φ s-τ 1)*(φ s-τ 2)):=by ring
      _=(φ c)^3*((φ s)^3+1/4):=by rw [cubic_product τ hτ hroot]
      _=φ (D*t^2):=by
        rw [←hsq]
        simp only [map_mul,map_pow,map_add,map_div₀,map_one,map_ofNat]
      _=(φ (r*t))^2:=by rw [←hr];simp [mul_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with H|H
  · exact Or.inl H
  · exact Or.inr (by rw [map_neg];exact H)
theorem product_fixed (τ ρ:Fin 3→K)(hτ:Function.Injective τ)
    (hroot:∀i,(τ i)^3= -1/4)(c s D t r:E)
    (hρ:∀i,(ρ i)^2=(algebraMap E K c)*(algebraMap E K s-τ i))
    (hsq:c^3*(s^3+1/4)=D*t^2)(hr:r^2=D)(g:K≃ₐ[E] K):
    g (ρ 0*ρ 1*ρ 2)=ρ 0*ρ 1*ρ 2:=by
  rcases product_in_base τ ρ hτ hroot c s D t r hρ hsq hr with H|H
  · rw [H,AlgEquiv.commutes]
  · rw [H,AlgEquiv.commutes]
theorem rho_nonzero (τ ρ:Fin 3→K)(hτ:Function.Injective τ)
    (hroot:∀i,(τ i)^3= -1/4)(c s D t r:E)(hD:D≠0)(ht:t≠0)
    (hρ:∀i,(ρ i)^2=(algebraMap E K c)*(algebraMap E K s-τ i))
    (hsq:c^3*(s^3+1/4)=D*t^2)(hr:r^2=D):
    ∀ i,ρ i≠0:=by
  have hr0:r≠0:=by intro H;apply hD;rw [←hr,H,zero_pow (by decide:2≠0)]
  have H:(ρ 0*ρ 1*ρ 2)≠0:=by
    rcases product_in_base τ ρ hτ hroot c s D t r hρ hsq hr with H|H
    · rw [H];exact (map_ne_zero (algebraMap E K)).2 (mul_ne_zero hr0 ht)
    · rw [H];exact (map_ne_zero (algebraMap E K)).2 (neg_ne_zero.mpr (mul_ne_zero hr0 ht))
  have E:=mul_ne_zero_iff.mp H
  intro i
  fin_cases i
  · exact (mul_ne_zero_iff.mp E.1).1
  · exact (mul_ne_zero_iff.mp E.1).2
  · exact E.2
#print axioms cubic_factor
#print axioms cubic_product
#print axioms product_in_base
#print axioms product_fixed
#print axioms rho_nonzero
end D5RayActualProduct


