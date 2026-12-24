import RR1296D4B2ActualNormSign
namespace RR1296D4B2ActualGammaIdempotentWitness
variable {R : Type*} [CommRing R]
theorem actual_binary6_idempotent (w h : R) (hwh : w*h= -w) (hh : h*h= -h) :
    (h+1)^2=h+1 ∧ w*(h+1)=0 ∧ h*(h+1)=0 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination hh
  · linear_combination hwh
  · linear_combination hh

theorem actual_four_idempotent_product (v : Fin 4→R) (hv : ∀ j,(v j)^2=v j) :
    (∏ j,v j)^2=∏ j,v j := by
  rw [←Finset.prod_pow]
  simp_rw [hv]
theorem actual_beta_on_direct_factors (V B : R) (hV : V^2=V) :
    (1+V*(B-1))*V=B*V ∧ (1+V*(B-1))*(1-V)=1-V := by
  constructor
  · linear_combination (B-1)*hV
  · linear_combination -(B-1)*hV

theorem actual_beta_last_integer (r l Z ell : ℤ) (hr : ell=r*l) : Z-ell+r*l=Z := by rw [hr]; ring

theorem actual_beta_last_integer_exists (r Z ell : ℤ) (hr : r∣ell) : ∃ l : ℤ, Z-ell+r*l=Z := by obtain ⟨l,hl⟩ := hr; exact ⟨l,actual_beta_last_integer r l Z ell hl⟩
#print axioms actual_binary6_idempotent
#print axioms actual_four_idempotent_product
#print axioms actual_beta_on_direct_factors
#print axioms actual_beta_last_integer_exists
end RR1296D4B2ActualGammaIdempotentWitness
