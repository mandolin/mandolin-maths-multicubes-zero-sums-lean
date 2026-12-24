import Mathlib.LinearAlgebra.Matrix.Adjugate
import RR1296D4B2ActualLowerBankAllNeutral
namespace RR1296D4B2ActualKernelSeedReverse
open Matrix
variable {K ι ρ:Type*}[Field K][Fintype ι][DecidableEq ι][Fintype ρ]
-- Literal D6Tag1RealCenteredKernel.raw formula, and original Bridge358 homogeneous_kernel selection.
def raw (M:Matrix ι ι K)(F:Matrix ι ρ K)(b:ρ→K):ι⊕ρ→K:=Sum.elim (-(M.adjugate *ᵥ (F *ᵥ b))) (M.det • b)
lemma actual_kernel_seed_reverse (M:Matrix ι ι K)(F:Matrix ι ρ K)(hdet:M.det≠0)(x:ι→K)(y:ρ→K)
 (hker:M*ᵥ x+F*ᵥ y=0):∃ b:ρ→K,raw M F b=Sum.elim x y := by
 let b:ρ→K:=M.det⁻¹ • y
 have Hy:M.det•b=y:=by unfold b;rw [smul_smul,mul_inv_cancel₀ hdet,one_smul]
 have Hx:-(M.adjugate*ᵥ(F*ᵥ b))=x := by
  have H0:=congrArg (fun z=>M.adjugate*ᵥz) hker
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero] at H0
  have H1:M.det • (-(M.adjugate*ᵥ(F*ᵥ b)))=M.det•x := by
   rw [smul_neg,←Matrix.mulVec_smul,←Matrix.mulVec_smul,Hy]
   exact (eq_neg_of_add_eq_zero_left H0).symm
  have H2:=congrArg (fun z=>M.det⁻¹ • z) H1
  simpa only [smul_smul,inv_mul_cancel₀ hdet,one_smul] using H2
 exact ⟨b,funext (fun j=>by cases j with | inl i=>exact congrFun Hx i | inr i=>exact congrFun Hy i)⟩
lemma actual_integer_kernel_seed_reverse (q:ℕ)[Fact q.Prime](M:Matrix (Fin 18) (Fin 18) (ZMod q))(F:Matrix (Fin 18) (Fin 6) (ZMod q))(hdet:M.det≠0)(x:Fin 18→ZMod q)(y:Fin 6→ZMod q)
 (hker:M*ᵥ x+F*ᵥ y=0):∃ b:Fin 6→ℤ,raw M F (fun j=>(b j:ZMod q))=Sum.elim x y:=by
 obtain ⟨b,hb⟩:=actual_kernel_seed_reverse M F hdet x y hker
 have H (j:Fin 6):∃ z:ℤ,(z:ZMod q)=b j:=ZMod.intCast_surjective _
 choose z hz using H
 exact ⟨z,by simpa only [hz] using hb⟩
#print axioms actual_integer_kernel_seed_reverse
end RR1296D4B2ActualKernelSeedReverse

