import RR1296D3ProjectiveFiberBoundary
namespace RR1296D3ProjectiveChartsValidity
open RR1296D3ProjectiveFiberBoundary
variable {K : Type*} [Field K] [CharZero K]
def onTarget (g : Fin 4) (P : K×K×K) : Prop :=
  P.2.1^2*P.2.2 = if g=3 then P.1^3+4*P.2.2^3 else 4*P.1^3+P.2.2^3
def nonzeroTriple (P : K×K×K) : Prop := P.1≠0 ∨ P.2.1≠0 ∨ P.2.2≠0
theorem finiteImage_target (g : Fin 4) (s z : K) (hc : 4*z^3=s^6-1) :
    onTarget g (finiteImage g s z) := by
  fin_cases g
  · change (s^3)^2*1=4*z^3+1^3
    linear_combination -hc
  · change 1^2*s^3=4*(-z*s)^3+(s^3)^3
    linear_combination s^3*hc
  · change (s^6+1)^2*(2*s^3)=4*(2*z^2*s)^3+(2*s^3)^3
    linear_combination -2*s^3*(4*z^3+s^6-1)*hc
  · change (s^6+1)^2*(2*z^3)=(2*s^2*z)^3+4*(2*z^3)^3
    linear_combination -2*z^3*(4*z^3+s^6-1)*hc
theorem infinityImage_target (g : Fin 4) (t w : K) (hc : 4*w^3=1-t^6) :
    onTarget g (infinityImage g t w) := by
  fin_cases g
  · change 1^2*t^3=4*(w*t)^3+(t^3)^3
    linear_combination -t^3*hc
  · change (t^3)^2*1=4*(-w)^3+1^3
    linear_combination hc
  · change (1+t^6)^2*(2*t^3)=4*(2*w^2*t)^3+(2*t^3)^3
    linear_combination -2*t^3*(4*w^3+1-t^6)*hc
  · change (1+t^6)^2*(2*w^3)=(2*t^2*w)^3+4*(2*w^3)^3
    linear_combination -2*w^3*(4*w^3+1-t^6)*hc
theorem finiteImage_nonzero (g : Fin 4) (s z : K) (hc : 4*z^3=s^6-1) :
    nonzeroTriple (finiteImage g s z) := by
  fin_cases g
  · change z≠0 ∨ s^3≠0 ∨ (1:K)≠0
    exact Or.inr (Or.inr (by norm_num))
  · change -z*s≠0 ∨ (1:K)≠0 ∨ s^3≠0
    exact Or.inr (Or.inl (by norm_num))
  · change 2*z^2*s≠0 ∨ s^6+1≠0 ∨ 2*s^3≠0
    by_cases hs : s=0
    · rw [hs]
      exact Or.inr (Or.inl (by norm_num))
    · exact Or.inr (Or.inr (mul_ne_zero (by norm_num) (pow_ne_zero _ hs)))
  · change 2*s^2*z≠0 ∨ s^6+1≠0 ∨ 2*z^3≠0
    by_cases hz : z=0
    · rw [hz,zero_pow (by decide : 3≠0),mul_zero] at hc
      have E : s^6=1 := by linear_combination -hc
      exact Or.inr (Or.inl (by rw [E]; norm_num))
    · exact Or.inr (Or.inr (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)))
theorem infinityImage_nonzero (g : Fin 4) (t w : K) (hc : 4*w^3=1-t^6) :
    nonzeroTriple (infinityImage g t w) := by
  fin_cases g
  · change w*t≠0 ∨ (1:K)≠0 ∨ t^3≠0
    exact Or.inr (Or.inl (by norm_num))
  · change -w≠0 ∨ t^3≠0 ∨ (1:K)≠0
    exact Or.inr (Or.inr (by norm_num))
  · change 2*w^2*t≠0 ∨ 1+t^6≠0 ∨ 2*t^3≠0
    by_cases ht : t=0
    · rw [ht]
      exact Or.inr (Or.inl (by norm_num))
    · exact Or.inr (Or.inr (mul_ne_zero (by norm_num) (pow_ne_zero _ ht)))
  · change 2*t^2*w≠0 ∨ 1+t^6≠0 ∨ 2*w^3≠0
    by_cases hw : w=0
    · rw [hw,zero_pow (by decide : 3≠0),mul_zero] at hc
      have E : t^6=1 := by linear_combination hc
      exact Or.inr (Or.inl (by rw [E]; norm_num))
    · exact Or.inr (Or.inr (mul_ne_zero (by norm_num) (pow_ne_zero _ hw)))
def projectiveScale (c : K) (P : K×K×K) : K×K×K := (c*P.1,c*P.2.1,c*P.2.2)
theorem overlap_actual_scaling (g : Fin 4) (s z : K) (hs : s≠0) :
    infinityImage g s⁻¹ (z/s^2)=
      projectiveScale ((s⁻¹)^(if g.val<2 then 3 else 6)) (finiteImage g s z) := by
  fin_cases g
  · change (z/s^2*s⁻¹,1,(s⁻¹)^3) = ((s⁻¹)^3*z,(s⁻¹)^3*s^3,(s⁻¹)^3*1)
    simp only [Prod.mk.injEq]
    constructor
    · field_simp [hs]
    · constructor <;> field_simp [hs]
  · change (- (z/s^2),(s⁻¹)^3,1) = ((s⁻¹)^3*(-z*s),(s⁻¹)^3*1,(s⁻¹)^3*s^3)
    simp only [Prod.mk.injEq]
    constructor
    · field_simp [hs]
    · constructor <;> field_simp [hs]
  · change (2*(z/s^2)^2*s⁻¹,1+(s⁻¹)^6,2*(s⁻¹)^3) =
      ((s⁻¹)^6*(2*z^2*s),(s⁻¹)^6*(s^6+1),(s⁻¹)^6*(2*s^3))
    simp only [Prod.mk.injEq]
    constructor
    · field_simp [hs] <;> ring
    · constructor <;> field_simp [hs] <;> ring
  · change (2*(s⁻¹)^2*(z/s^2),1+(s⁻¹)^6,2*(z/s^2)^3) =
      ((s⁻¹)^6*(2*s^2*z),(s⁻¹)^6*(s^6+1),(s⁻¹)^6*(2*z^3))
    simp only [Prod.mk.injEq]
    constructor
    · field_simp [hs] <;> ring
    · constructor <;> field_simp [hs] <;> ring
#print axioms finiteImage_target
#print axioms infinityImage_target
#print axioms finiteImage_nonzero
#print axioms infinityImage_nonzero
#print axioms overlap_actual_scaling
end RR1296D3ProjectiveChartsValidity