import D6ActualNewtonProduct
import D6ActualTrace4Roots
set_option linter.all false
namespace D6ActualJbase
open Polynomial GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K : Type*} [Field K] [CharZero K]
noncomputable def jointE (t : Fin 4→Fin 3→K) : K[X] := newtonProduct fun a : JointRoots => ∏ j, t j (a j)
theorem physical_newton_81 (R : K) (fs : Fin 4→Fact K) (t : Fin 4→Fin 3→K)
    (hc : ∀ j, (fs j).c=t j 0+t j 1+t j 2)
    (hB : ∀ j, R*(fs j).B=t j 0*t j 1+t j 0*t j 2+t j 1*t j 2)
    (hA : ∀ j, R*(fs j).a=t j 0*t j 1*t j 2) (n : Nat) :
    tot R (newtonReg R (trace4 R fs) n)=(jointE t).coeff n :=
  physical_newton_e R (trace4 R fs) _ (physical_trace4_roots R fs t hc hB hA) n
noncomputable def physicalExtraShift (R : K) (fs : Fin 4→Fact K) (sh : Fin 4→Nat) (n : Nat) : K :=
  ∑ i : Fin (n+1), ((-1:K)^i.val * ∏ j : Fin 4, momAt R (fs j) (i.val+sh j)) *
    tot R (newtonReg R (trace4 R fs) (n-i.val))
theorem physical_extra_omit_coeff (R : K) (fs : Fin 4→Fact K) (w t : Fin 4→Fin 3→K)
    (he : ∀ j n, momAt R (fs j) n=∑ k : Fin 3, w j k*t j k^n)
    (hn : ∀ n, tot R (newtonReg R (trace4 R fs) n)=(jointE t).coeff n)
    (sh : Fin 4→Nat) (n : Nat) :
    physicalExtraShift R fs sh n =
      (spectralWeighted (fun a=>linearRev (jointRho t a))
         (fun a=>C (jointWeight (shiftedWeight w t sh) a))).coeff n := by
  rw [spectral_moments_coeff]
  unfold physicalExtraShift
  simp only [he,hn,←physical_joint_shifted_moment]
  rfl
theorem physical_W_as_shift (R : K) (fs : Fin 4→Fact K) (j : Fin 5) (n : Fin 81) :
    physicalW R fs j n =
      physicalExtraShift R fs (fun k=>if k.val+1=j.val then 1 else 0) n.val := rfl
#print axioms physical_newton_81
#print axioms physical_extra_omit_coeff
#print axioms physical_W_as_shift
end D6ActualJbase

