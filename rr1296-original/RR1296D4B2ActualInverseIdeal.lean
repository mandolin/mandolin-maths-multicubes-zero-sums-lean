import RR1296D4B2IdealInverseCore
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.FieldDivision
namespace RR1296D4B2ActualInverseIdeal
open Polynomial RR1296D4B2IdealInverseCore
noncomputable def sourceQuotient (f : ℤ[X]) (t : ℤ) : ℤ[X] := f /ₘ (X-C t)
theorem sourceQuotient_eval (f : ℤ[X]) (t : ℤ) : (sourceQuotient f t).eval t=f.derivative.eval t := by
  have H := divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative f t
  have E := congrArg (eval t : ℤ[X]→ℤ) H
  simpa [sourceQuotient] using E
theorem actual_source_complementary_ideal (f : ℤ[X]) (n t : ℤ) (hf : n∣f.eval t) (hc : IsCoprime n (f.derivative.eval t)) :
    Ideal.span ({AdjoinRoot.of f n,AdjoinRoot.root f-AdjoinRoot.of f t}:Set (AdjoinRoot f))*
    Ideal.span ({AdjoinRoot.of f n,AdjoinRoot.mk f (sourceQuotient f t)}:Set (AdjoinRoot f))=
    Ideal.span ({AdjoinRoot.of f n}:Set (AdjoinRoot f)) := by
  let x := AdjoinRoot.root f-AdjoinRoot.of f t
  let q := AdjoinRoot.mk f (sourceQuotient f t)
  let q0 := AdjoinRoot.of f (f.derivative.eval t)
  let r := AdjoinRoot.mk f ((sourceQuotient f t) /ₘ (X-C t))
  obtain ⟨c,he⟩ := hf
  obtain ⟨u,w,huw⟩ := hc
  have H := modByMonic_add_div f (X-C t)
  rw [modByMonic_X_sub_C_eq_C_eval,he] at H
  have E := congrArg (AdjoinRoot.mk f) H
  have E1 : (AdjoinRoot.of f n)*(AdjoinRoot.of f c)+x*q=0 := by
    simpa only [map_add,map_mul,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C,AdjoinRoot.mk_self,x,q,sourceQuotient] using E
  have H1 := modByMonic_add_div (sourceQuotient f t) (X-C t)
  rw [modByMonic_X_sub_C_eq_C_eval,sourceQuotient_eval] at H1
  have E2 : q0+x*r=q := by
    simpa only [map_add,map_mul,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C,q0,x,r,q] using congrArg (AdjoinRoot.mk f) H1
  have hbez : AdjoinRoot.of f u * AdjoinRoot.of f n+AdjoinRoot.of f w*q0=1 := by
    simpa only [map_add,map_mul,map_one,q0] using congrArg (AdjoinRoot.of f) huw
  apply inverse_ideal_from_derivative_Bezout (AdjoinRoot.of f n) x q (-AdjoinRoot.of f c) q0 r (AdjoinRoot.of f u) (AdjoinRoot.of f w) _ E2.symm hbez
  linear_combination E1
#print axioms sourceQuotient_eval
#print axioms actual_source_complementary_ideal
end RR1296D4B2ActualInverseIdeal
