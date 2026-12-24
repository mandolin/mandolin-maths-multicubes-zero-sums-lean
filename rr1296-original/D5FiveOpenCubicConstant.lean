import Mathlib.NumberTheory.FLT.Polynomial
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace D5FiveOpenCubicConstant
open Polynomial EuclideanDomain UniqueFactorizationMonoid
/-- The exact original fiveopen cubic has no nonconstant coprime
    solution over Q[t], including the coefficient 4. -/
theorem coprime_constant (f g h:ℚ[X])(hf:f≠0)(hg:g≠0)(hc:IsCoprime f g)
    (H:f^3+g^3+4*h^3=0):f.natDegree=0∧g.natDegree=0∧h.natDegree=0:=by
  by_cases hz:h=0
  · have E:f^3+g^3=0:=by simpa [hz] using H
    have D:f^3∣g^3:=⟨-1,by linear_combination E⟩
    have D':g^3∣f^3:=⟨-1,by linear_combination E⟩
    obtain ⟨a,ha⟩:=(pow_dvd_pow_iff_dvd (by decide:3≠0)).1 D
    obtain ⟨b,hb⟩:=(pow_dvd_pow_iff_dvd (by decide:3≠0)).1 D'
    obtain ⟨u,v,huv⟩:=hc
    have Hf:f*(u+v*a)=1:=by rw [ha] at huv;linear_combination huv
    have hfu:IsUnit f:=⟨⟨f,u+v*a,Hf,by rw [mul_comm];exact Hf⟩,rfl⟩
    have Hg:g*(u*b+v)=1:=by rw [hb] at huv;linear_combination huv
    have hgu:IsUnit g:=⟨⟨g,u*b+v,Hg,by rw [mul_comm];exact Hg⟩,rfl⟩
    exact ⟨natDegree_eq_zero_of_isUnit hfu,natDegree_eq_zero_of_isUnit hgu,by simp [hz]⟩
  · have E:C (1:ℚ)*f^3+C (1:ℚ)*g^3+C (4:ℚ)*h^3=0:=by simpa [show C (4:ℚ)=(4:ℚ[X]) by exact map_ofNat (C:ℚ→+*ℚ[X]) 4] using H
    exact Polynomial.flt_catalan (p:=3) (q:=3) (r:=3) (by decide) (by decide) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num)
      hf hg hz hc (by norm_num) (by norm_num) (by norm_num) E

/-- Remove the actual common polynomial gcd from f,g; the same gcd
    divides the third polynomial by the cubic identity. Thus the
    three original polynomials have a single scalar polynomial
    factor and constant projective ratio. -/
theorem common_polynomial_factor (f g h:ℚ[X])(hf:f≠0)(hg:g≠0)
    (H:f^3+g^3+4*h^3=0):
    ∃ d:ℚ[X],d≠0∧∃ r s t:ℚ,r≠0∧s≠0∧f=d*C r∧g=d*C s∧h=d*C t:=by
  let d:=EuclideanDomain.gcd f g
  have hd:d≠0:=by
    intro E
    exact hf ((EuclideanDomain.gcd_eq_zero_iff.mp E).1)
  obtain ⟨f',Ef⟩:=EuclideanDomain.gcd_dvd_left f g
  obtain ⟨g',Eg⟩:=EuclideanDomain.gcd_dvd_right f g
  change f=d*f' at Ef
  change g=d*g' at Eg
  have hf':f'≠0:=by intro E;apply hf;rw [Ef,E,mul_zero]
  have hg':g'≠0:=by intro E;apply hg;rw [Eg,E,mul_zero]
  have Hd:d^3∣h^3:=by
    refine ⟨C (-1/4:ℚ)*(f'^3+g'^3),?_⟩
    rw [Ef,Eg] at H
    have E:(4:ℚ[X])*C (-1/4:ℚ)= -1:=by
      change C (4:ℚ)*C (-1/4:ℚ)= -1
      rw [←C_mul];norm_num
    -- multiply the goal by nonzero constant before using H
    apply mul_left_cancel₀ (show (4:ℚ[X])≠0 by norm_num)
    calc
      _ = -(d*f')^3-(d*g')^3 :=by linear_combination H
      _ = 4*(d^3*(C (-1/4:ℚ)*(f'^3+g'^3))) :=by
        calc
          _ = d^3*((-1:ℚ[X])*(f'^3+g'^3)):=by ring
          _ = _ :=by rw [←E];ring
  obtain ⟨h',Eh⟩:=(pow_dvd_pow_iff_dvd (by decide:3≠0)).1 Hd
  have Hc:IsCoprime f' g':=by
    have HH:=EuclideanDomain.gcd_eq_gcd_ab f g
    let U:=EuclideanDomain.gcdA f g
    let V:=EuclideanDomain.gcdB f g
    change d=f*U+g*V at HH
    rw [Ef,Eg] at HH
    refine ⟨U,V,?_⟩
    apply mul_left_cancel₀ hd
    linear_combination -HH
  have HH:f'^3+g'^3+4*h'^3=0:=by
    apply mul_left_cancel₀ (pow_ne_zero 3 hd)
    rw [mul_zero]
    rw [Ef,Eg,Eh] at H
    linear_combination H
  obtain ⟨hf0,hg0,hh0⟩:=coprime_constant f' g' h' hf' hg' Hc HH
  have F:=eq_C_of_natDegree_eq_zero hf0
  have G:=eq_C_of_natDegree_eq_zero hg0
  have J:=eq_C_of_natDegree_eq_zero hh0
  refine ⟨d,hd,f'.coeff 0,g'.coeff 0,h'.coeff 0,?_,?_,?_,?_,?_⟩
  · intro E;apply hf';rw [F,E,C_0]
  · intro E;apply hg';rw [G,E,C_0]
  · rw [Ef,←F]
  · rw [Eg,←G]
  · rw [Eh,←J]
#print axioms coprime_constant
#print axioms common_polynomial_factor
end D5FiveOpenCubicConstant
