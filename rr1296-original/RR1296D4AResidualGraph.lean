import RR1296D4AActualSectionNorm
import Mathlib.Algebra.Polynomial.Derivative
namespace RR1296D4AResidualGraph
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D4AActualSectionNorm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def sectionU (p : ActualAffine K) : Polynomial K :=
  (normalEquiv p 2)^2*rrBottom-(normalEquiv p 0)*(normalEquiv p 1)
noncomputable def sectionV (p : ActualAffine K) : Polynomial K :=
  (normalEquiv p 1)^2-(normalEquiv p 0)*(normalEquiv p 2)
theorem section_graph_relation (p : ActualAffine K) (s z : K)
    (hz : z^3=rrBottom.eval s)
    (h : (normalEquiv p 0).eval s+(normalEquiv p 1).eval s*z+(normalEquiv p 2).eval s*z^2=0) :
    (sectionV p).eval s*z=(sectionU p).eval s := by
  unfold sectionV sectionU
  simp only [eval_sub,eval_mul,eval_pow]
  rw [←hz]
  linear_combination ((normalEquiv p 1).eval s-(normalEquiv p 2).eval s*z)*h
theorem norm_derivative_formula (p : ActualAffine K) (s : K) :
    (sectionNorm p).derivative.eval s =
      3*((normalEquiv p 0).derivative.eval s*((normalEquiv p 0).eval s^2-(normalEquiv p 1).eval s*(normalEquiv p 2).eval s*rrBottom.eval s)
      +(normalEquiv p 1).derivative.eval s*rrBottom.eval s*(sectionV p).eval s
      +(normalEquiv p 2).derivative.eval s*rrBottom.eval s*(sectionU p).eval s)
      +rrBottom.derivative.eval s*((normalEquiv p 1).eval s*(sectionV p).eval s+2*(normalEquiv p 2).eval s*(sectionU p).eval s) := by
  unfold sectionNorm sectionU sectionV
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_natCast,derivative_ofNat,eval_add,eval_sub,eval_mul,eval_pow,eval_natCast,eval_ofNat,eval_C,eval_zero]
  ring
theorem sectionV_nonzero_of_simple_norm (p : ActualAffine K) (s z : K)
    (hz : z^3=rrBottom.eval s)
    (h : (normalEquiv p 0).eval s+(normalEquiv p 1).eval s*z+(normalEquiv p 2).eval s*z^2=0)
    (hs : (sectionNorm p).derivative.eval s≠0) : (sectionV p).eval s≠0 := by
  intro hv
  have hu := section_graph_relation p s z hz h
  rw [hv,zero_mul] at hu
  have hA : (normalEquiv p 0).eval s^2-(normalEquiv p 1).eval s*(normalEquiv p 2).eval s*rrBottom.eval s=0 := by
    unfold sectionV at hv
    simp only [eval_sub,eval_mul,eval_pow] at hv
    rw [←hz]
    linear_combination ((normalEquiv p 0).eval s-(normalEquiv p 1).eval s*z)*h+z^2*hv
  rw [norm_derivative_formula,hA,hv,←hu] at hs
  simp at hs
theorem residual_simple_norm (p : ActualAffine K) (E D : K[X]) (s : K)
    (hN : sectionNorm p=E*D) (hD : D.eval s=0) (hE : E.eval s≠0) (hD' : D.derivative.eval s≠0) :
    (sectionNorm p).derivative.eval s≠0 := by
  rw [hN,derivative_mul,eval_add,eval_mul,eval_mul,hD,mul_zero,zero_add]
  exact mul_ne_zero hE hD'
theorem residual_V_nonzero (p : ActualAffine K) (E D : K[X]) (s z : K)
    (hN : sectionNorm p=E*D) (hD : D.eval s=0) (hE : E.eval s≠0) (hD' : D.derivative.eval s≠0)
    (hz : z^3=rrBottom.eval s)
    (h : (normalEquiv p 0).eval s+(normalEquiv p 1).eval s*z+(normalEquiv p 2).eval s*z^2=0) :
    (sectionV p).eval s≠0 :=
  sectionV_nonzero_of_simple_norm p s z hz h (residual_simple_norm p E D s hN hD hE hD')
#print axioms section_graph_relation
#print axioms norm_derivative_formula
#print axioms sectionV_nonzero_of_simple_norm
#print axioms residual_V_nonzero
end RR1296D4AResidualGraph


