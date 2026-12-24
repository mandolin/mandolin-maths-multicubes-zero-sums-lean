import RR1296D3ActualFiberInverse
namespace RR1296D3ProjectiveFiberBoundary
open Multicubes Polynomial RR1296D3ActualFiberMaps RR1296D3ActualFiberInverse
open RR1296D3ActiveCurvePoints
variable {K : Type*} [Field K] [CharZero K]
def finiteImage (g : Fin 4) (s z : K) : K×K×K :=
  if g=0 then (z,s^3,1) else if g=1 then (-z*s,1,s^3)
  else if g=2 then (2*z^2*s,s^6+1,2*s^3) else (2*s^2*z,s^6+1,2*z^3)
def infinityImage (g : Fin 4) (t w : K) : K×K×K :=
  if g=0 then (w*t,1,t^3) else if g=1 then (-w,t^3,1)
  else if g=2 then (2*w^2*t,1+t^6,2*t^3) else (2*t^2*w,1+t^6,2*w^3)
def projectiveMatches (P : K×K×K) (x y : K) : Prop :=
  P.2.2≠0 ∧ P.1=x*P.2.2 ∧ P.2.1= -y*P.2.2

theorem good_fourth_x_nonzero (x y : Fin 4 → K) (hg : goodParams x y) : x 3≠0 := by
  obtain ⟨_,he,_,_,_,hp,hm⟩ := hg
  intro hx
  rw [hx,zero_pow (by decide : 3≠0),zero_add] at he
  have H : (y 3+2)*(y 3-2)=0 := by linear_combination he
  exact mul_ne_zero hp hm H

theorem no_finite_boundary_match (x y : Fin 4 → K) (hg : goodParams x y)
    (hx0 : x 0≠0) (hx1 : x 1≠0) (g : Fin 4) (s z : K)
    (hm : projectiveMatches (finiteImage g s z) (x g) (y g)) : s≠0 ∧ z≠0 := by
  have hx3 := good_fourth_x_nonzero x y hg
  obtain ⟨_,_,hy0,hy1,hx2,_,_⟩ := hg
  constructor
  · intro he
    subst s
    fin_cases g
    · simp [projectiveMatches,finiteImage] at hm
      exact hy0 (by linear_combination hm.2)
    · simp [projectiveMatches,finiteImage] at hm
    · simp [projectiveMatches,finiteImage] at hm
    · change (2*z^3≠0 ∧ 2*0^2*z=x 3*(2*z^3) ∧ 0^6+1= -y 3*(2*z^3)) at hm
      exact mul_ne_zero hx3 hm.1 (by simpa using hm.2.1.symm)
  · intro he
    subst z
    fin_cases g
    · simp [projectiveMatches,finiteImage] at hm
      exact hx0 (by linear_combination -hm.1)
    · change (s^3≠0 ∧ -0*s=x 1*s^3 ∧ 1= -y 1*s^3) at hm
      exact mul_ne_zero hx1 hm.1 (by simpa using hm.2.1.symm)
    · change (2*s^3≠0 ∧ 2*0^2*s=x 2*(2*s^3) ∧ s^6+1= -y 2*(2*s^3)) at hm
      exact mul_ne_zero hx2 hm.1 (by simpa using hm.2.1.symm)
    · simp [projectiveMatches,finiteImage] at hm

theorem no_infinity_match (x y : Fin 4 → K) (hg : goodParams x y)
    (g : Fin 4) (w : K) :
    ¬ projectiveMatches (infinityImage g 0 w) (x g) (y g) := by
  have hx3 := good_fourth_x_nonzero x y hg
  obtain ⟨_,_,_,hy1,_,_,_⟩ := hg
  intro hm
  fin_cases g
  · simp [projectiveMatches,infinityImage] at hm
  · change (1:K)≠0 ∧ -w=x 1*1 ∧ (0:K)^3= -y 1*1 at hm
    exact hy1 (by linear_combination hm.2.2)
  · simp [projectiveMatches,infinityImage] at hm
  · change (2*w^3≠0 ∧ 2*0^2*w=x 3*(2*w^3) ∧ 1+0^6= -y 3*(2*w^3)) at hm
    exact mul_ne_zero hx3 hm.1 (by simpa using hm.2.1.symm)

theorem finite_matches_iff_map (g : Fin 4) (s z x y : K) (hs : s≠0) (hz : z≠0) :
    projectiveMatches (finiteImage g s z) x y ↔ mapX g s z=x ∧ mapY g s z= -y := by
  fin_cases g
  · change ((1:K)≠0 ∧ z=x*1 ∧ s^3= -y*1) ↔ z=x ∧ s^3= -y
    simp
  · change (s^3≠0 ∧ -z*s=x*s^3 ∧ 1= -y*s^3) ↔ -z/s^2=x ∧ (s^3)⁻¹= -y
    have H : s^3≠0 := pow_ne_zero _ hs
    have H2 : s^2≠0 := pow_ne_zero _ hs
    constructor
    · rintro ⟨_,hx,hy⟩
      constructor
      · apply (div_eq_iff H2).mpr
        apply mul_right_cancel₀ hs
        linear_combination hx
      · rw [inv_eq_one_div]
        exact (div_eq_iff H).mpr hy
    · rintro ⟨hx,hy⟩
      refine ⟨H,?_,?_⟩
      · field_simp [H2] at hx
        linear_combination s*hx
      · field_simp [H] at hy
        linear_combination hy
  · change (2*s^3≠0 ∧ 2*z^2*s=x*(2*s^3) ∧ s^6+1= -y*(2*s^3)) ↔ (z/s)^2=x ∧ (s^3+(s^3)⁻¹)/2= -y
    constructor
    · rintro ⟨_,hx,hy⟩
      constructor
      · field_simp [hs]
        apply mul_right_cancel₀ hs
        linear_combination hx/2
      · field_simp [hs]
        linear_combination hy
    · rintro ⟨hx,hy⟩
      refine ⟨mul_ne_zero (by norm_num) (pow_ne_zero 3 hs),?_,?_⟩
      · field_simp [hs] at hx
        linear_combination 2*s*hx
      · field_simp [hs] at hy
        linear_combination hy
  · change (2*z^3≠0 ∧ 2*s^2*z=x*(2*z^3) ∧ s^6+1= -y*(2*z^3)) ↔ (s/z)^2=x ∧ (s^6+1)/(2*z^3)= -y
    constructor
    · rintro ⟨_,hx,hy⟩
      constructor
      · field_simp [hz]
        apply mul_right_cancel₀ hz
        linear_combination hx/2
      · field_simp [hz]
        linear_combination hy
    · rintro ⟨hx,hy⟩
      refine ⟨mul_ne_zero (by norm_num) (pow_ne_zero 3 hz),?_,?_⟩
      · field_simp [hz] at hx
        linear_combination 2*z*hx
      · field_simp [hz] at hy
        linear_combination hy
theorem actual_projective_finite_fiber (x y : Fin 4 → K) (g : Fin 4) (s z : K)
    (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0) (hc : 4*z^3=s^6-1) :
    projectiveMatches (finiteImage g s z) (x g) (y g) ↔
      (rrVariableDivisor y g).eval s=0 ∧ (rrVariableZ x y g).eval s=z := by
  constructor
  · intro h
    obtain ⟨hs,hz⟩ := no_finite_boundary_match x y hg hx0 hx1 g s z h
    obtain ⟨hx,hy⟩ := (finite_matches_iff_map g s z (x g) (y g) hs hz).mp h
    exact actual_fibers_backward x y g s z hg hs hz hc hx hy
  · intro h
    obtain ⟨hs,hz,_,hx,hy⟩ := (actual_fibers_iff x y g s z hg hx0 hx1).mp h
    exact (finite_matches_iff_map g s z (x g) (y g) hs hz).mpr ⟨hx,hy⟩
#print axioms no_finite_boundary_match
#print axioms no_infinity_match
#print axioms finite_matches_iff_map
#print axioms actual_projective_finite_fiber
end RR1296D3ProjectiveFiberBoundary