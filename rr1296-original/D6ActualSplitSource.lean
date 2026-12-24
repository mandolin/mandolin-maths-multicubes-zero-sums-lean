import D6ActualBlockWeights
import D6ActualExtraV3
import D6ActualSpectralDegrees
import D6ActualSremReadTrue
set_option linter.all false
namespace D6ActualJbase
open Polynomial GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K : Type*} [Field K] [CharZero K]
noncomputable def lanePoly (t : Fin 4→Fin 3→K) (j : Fin 4) (q : Nat) : K[X] :=
  spectralWeighted (fun a=>linearRev (jointRho t a))
    (fun a=>C (jointWeight (fun k=>blockWeight (t k)) a)* C (t j (a j))^q)
theorem sh_weight (t : Fin 4→Fin 3→K) (j : Fin 4) (q : Nat) (a : JointRoots) :
    jointWeight (shiftedWeight (fun k=>blockWeight (t k)) t (shAt j q)) a =
      jointWeight (fun k=>blockWeight (t k)) a * (t j (a j))^q := by
  unfold jointWeight shiftedWeight
  rw [Finset.prod_mul_distrib]
  have h : (∏ i : Fin 4, t i (a i)^shAt j q i) = t j (a j)^q := by
    rw [Finset.prod_eq_single j]
    · simp [shAt]
    · intro i _ hi
      simp [shAt,hi]
    · simp
  rw [h]
theorem lanePoly_coeff_actual (R : K) (fs : Fin 4→Fact K) (t : Fin 4→Fin 3→K)
    (hc : ∀ j, (fs j).c=t j 0+t j 1+t j 2)
    (hB : ∀ j, R*(fs j).B=t j 0*t j 1+t j 0*t j 2+t j 1*t j 2)
    (hA : ∀ j, R*(fs j).a=t j 0*t j 1*t j 2)
    (hinj : ∀ j, Function.Injective (t j)) (j : Fin 4) (q n : Nat) :
    (lanePoly t j q).coeff n=physicalExtraShift R fs (shAt j q) n := by
  rw [physical_extra_omit_coeff R fs (fun k=>blockWeight (t k)) t
    (fun k n=>actual_block_weights R (fs k) (t k) n (hc k) (hB k) (hA k) (hinj k))
    (physical_newton_81 R fs t hc hB hA)]
  simp only [lanePoly,sh_weight,map_mul,map_pow]
#print axioms lanePoly_coeff_actual
end D6ActualJbase
