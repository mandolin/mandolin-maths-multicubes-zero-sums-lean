import D6ActualNewton81
set_option linter.all false
namespace D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K : Type*} [Field K] [CharZero K]
def blockWeight (t : Fin 3→K) : Fin 3→K :=
  ![t 0/((t 0-t 1)*(t 0-t 2)),t 1/((t 1-t 0)*(t 1-t 2)),t 2/((t 2-t 0)*(t 2-t 1))]
theorem actual_block_weights (R : K) (f : Fact K) (t : Fin 3→K) (n : Nat)
    (hc : f.c=t 0+t 1+t 2) (hB : R*f.B=t 0*t 1+t 0*t 2+t 1*t 2)
    (hA : R*f.a=t 0*t 1*t 2) (hinj : Function.Injective t) :
    momAt R f n=∑ k : Fin 3, blockWeight t k * t k ^ n := by
  rw [physical_momAt_roots R (t 0) (t 1) (t 2) f n hc hB hA
    (fun e=>by have hx := hinj e; contradiction)
    (fun e=>by have hx := hinj e; contradiction)
    (fun e=>by have hx := hinj e; contradiction)]
  simp [rootMom,Fin.sum_univ_succ,blockWeight,div_eq_mul_inv,pow_succ,add_assoc] <;> ring
#print axioms actual_block_weights
end D6ActualJbase

