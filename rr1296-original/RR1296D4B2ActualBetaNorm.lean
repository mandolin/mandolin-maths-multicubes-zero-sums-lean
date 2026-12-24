import RR1296D4B2ActualGammaIdempotentWitness
import Mathlib.RingTheory.Norm.Basic
namespace RR1296D4B2ActualBetaNorm
open Module
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Module.Free ℤ A] [Module.Finite ℤ A] [Module.Free ℤ B] [Module.Finite ℤ B]
theorem norm_prod_left_one (a : A) : Algebra.norm ℤ (a,(1:B))=Algebra.norm ℤ a := by
  have E : Algebra.lmul ℤ (A×B) (a,1) = LinearMap.prodMap (Algebra.lmul ℤ A a) (Algebra.lmul ℤ B 1) := by ext x <;> rfl
  rw [Algebra.norm_apply,E,LinearMap.det_prodMap,←Algebra.norm_apply,←Algebra.norm_apply,map_one,mul_one]
theorem actual_beta_norm_from_direct_factor (e : R≃ₐ[ℤ]A×B) (V W : R) (beta : A) (junk : B)
    (hV : e V=(1,0)) (hW : e W=(beta,junk)) : Algebra.norm ℤ (1+V*(W-1))=Algebra.norm ℤ beta := by
  have E : e (1+V*(W-1))=(beta,1) := by rw [map_add,map_mul,map_sub,map_one,hV,hW];ext <;> simp
  rw [←Algebra.norm_eq_of_algEquiv e,E,norm_prod_left_one]
theorem actual_program_q_from_norm (r q q' : ℤ) (hr : r≠0) (X : R)
    (hN : Algebra.norm ℤ X=r*q) (hprod : Algebra.norm ℤ X=r*q') : q'=q := mul_left_cancel₀ hr (hprod.symm.trans hN)
#print axioms actual_beta_norm_from_direct_factor
#print axioms actual_program_q_from_norm
end RR1296D4B2ActualBetaNorm

