import RR1296D4B2ActualNormSign
namespace RR1296D4B2ActualPiBasis
variable {K : Type*} [Field K] [CharZero K]
noncomputable def piRoot (u i : K) : K := (1+i)*u^2/2
theorem pi_power_identities (u i : K) (hu : u^3=2) (hi : i^2= -1) :
    (piRoot u i)^2=i*u ∧ (piRoot u i)^3=i-1 ∧ (piRoot u i)^4= -u^2 ∧ (piRoot u i)^5= -u-i*u := by
  let p := piRoot u i
  have A : (1+i)^2=2*i := by linear_combination hi
  have B : u^4=2*u := by linear_combination u*hu
  have h2 : p^2=i*u := by
    unfold p piRoot
    rw [div_pow,mul_pow,show (u^2)^2=u^4 by ring,A,B]
    ring
  have h3 : p^3=i-1 := by
    rw [show p^3=p^2*p by ring,h2]
    unfold p piRoot
    calc i*u*((1+i)*u^2/2) = i*(1+i)*(u^3/2) := by ring
      _=i-1 := by rw [hu]; linear_combination hi
  have h4 : p^4= -u^2 := by
    rw [show p^4=p^3*p by ring,h3]
    unfold p piRoot
    calc (i-1)*((1+i)*u^2/2)=((i^2-1)/2)*u^2 := by ring
      _= -u^2 := by rw [hi];ring
  have h5 : p^5= -u-i*u := by
    rw [show p^5=p^3*p^2 by ring,h3,h2]
    linear_combination u*hi
  exact ⟨h2,h3,h4,h5⟩
theorem actual_pi_six_to_old (u i a b c d e z : K) (hu : u^3=2) (hi : i^2= -1) :
    let p := piRoot u i
    2*(a+b*p+c*p^2+d*p^3+e*p^4+z*p^5)=2*(a-d)+(-2*z)*u+(b-2*e)*u^2+2*d*i+2*(c-z)*(i*u)+b*(i*u^2) := by
  obtain ⟨h2,h3,h4,h5⟩ := pi_power_identities u i hu hi
  dsimp only
  rw [h2,h3,h4,h5]
  unfold piRoot
  ring
theorem actual_pi_inverse_basis (u i : K) (hu : u^3=2) (hi : i^2= -1) :
    let p := piRoot u i
    u= -p^2-p^5 ∧ u^2= -p^4 ∧ i=1+p^3 ∧ i*u=p^2 ∧ i*u^2=2*p+p^4 := by
  obtain ⟨h2,h3,h4,h5⟩ := pi_power_identities u i hu hi
  dsimp only
  rw [h2,h3,h4,h5]
  unfold piRoot
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  exact ⟨rfl,by ring⟩
theorem actual_phiold_row {A : Type*} [AddCommGroup A] (u i : K) (hu : u^3=2) (hi : i^2= -1) (φ : K→+A) :
    let p := piRoot u i
    φ u= -φ (p^2)-φ (p^5) ∧ φ (u^2)= -φ (p^4) ∧ φ i=φ 1+φ (p^3) ∧ φ (i*u)=φ (p^2) ∧ φ (i*u^2)=2 • φ p+φ (p^4) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := actual_pi_inverse_basis u i hu hi
  dsimp only at *
  refine ⟨?_,?_,?_,?_,?_⟩
  · nth_rw 1 [h1]
    rw [map_sub,map_neg]
  · rw [h2,map_neg]
  · nth_rw 1 [h3]
    rw [map_add]
  · rw [h4]
  · rw [h5,map_add,two_mul,map_add,two_nsmul]
#print axioms actual_pi_six_to_old
#print axioms actual_phiold_row
end RR1296D4B2ActualPiBasis

