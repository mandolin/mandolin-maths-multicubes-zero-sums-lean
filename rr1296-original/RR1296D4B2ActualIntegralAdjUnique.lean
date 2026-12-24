import RR1296D4B2ActualSameQIdealKernel
import Mathlib.RingTheory.Norm.Basic
namespace RR1296D4B2ActualIntegralAdjUnique
open Matrix Module
variable {O:Type*} [CommRing O] {ι:Type*}[Fintype ι][DecidableEq ι]
noncomputable def mulMat (B:Basis ι ℤ O) (x:O) : Matrix ι ι ℤ := LinearMap.toMatrix B B (Algebra.lmul ℤ O x)
lemma actual_integral_mul_action (B:Basis ι ℤ O) (x y:O) :
    mulMat B x *ᵥ B.equivFun y=B.equivFun (x*y) := by
  have E:=LinearMap.toMatrix_mulVec_repr B B (Algebra.lmul ℤ O x) y
  rw [←Basis.equivFun_apply,←Basis.equivFun_apply] at E
  exact E
lemma actual_integral_det (B:Basis ι ℤ O) (x:O) : (mulMat B x).det=Algebra.norm ℤ x := by
  letI := Module.Free.of_basis B
  letI := Module.Finite.of_basis B
  rw [mulMat,LinearMap.det_toMatrix,Algebra.norm_apply]
theorem actual_C_is_adjugate_one (B:Basis ι ℤ O) (x C:O) (hN:Algebra.norm ℤ x≠0)
    (h:x*C=(Algebra.norm ℤ x:O)) : B.equivFun C=(mulMat B x).adjugate *ᵥ B.equivFun 1 := by
  let M:=mulMat B x
  have hM:M.det=Algebra.norm ℤ x:=actual_integral_det B x
  have hM0:M.det≠0 := by rw [hM];exact hN
  have H:M*ᵥB.equivFun C=M.det • B.equivFun 1 := by
    rw [actual_integral_mul_action,h,show ((Algebra.norm ℤ x):O)=Algebra.norm ℤ x • (1:O) by simp,hM,map_smul]
  have H0:M*ᵥ(M.adjugate*ᵥB.equivFun 1)=M.det • B.equivFun 1 := by
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]
  have Ha (v:ι→ℤ) : M.adjugate*ᵥ(M*ᵥv)=M.det • v := by rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  have E: M.det • B.equivFun C=M.det • (M.adjugate*ᵥB.equivFun 1) :=
    (Ha _).symm.trans ((congrArg (fun v=>M.adjugate*ᵥv) (H.trans H0.symm)).trans (Ha _))
  funext i
  exact mul_left_cancel₀ hM0 (congrFun E i)
theorem actual_C_modq_adjugate (B:Basis ι ℤ O) (x C:O) (hN:Algebra.norm ℤ x≠0)
    (h:x*C=(Algebra.norm ℤ x:O)) (q:ℕ) :
    (fun i=>(B.equivFun C i:ZMod q))=((Int.castRingHom (ZMod q)).mapMatrix (mulMat B x)).adjugate *ᵥ (fun i=>(B.equivFun 1 i:ZMod q)) := by
  rw [actual_C_is_adjugate_one B x C hN h]
  have H:=funext (RingHom.map_mulVec (Int.castRingHom (ZMod q)) (mulMat B x).adjugate (B.equivFun 1))
  change _=(Int.castRingHom (ZMod q)).mapMatrix (mulMat B x).adjugate *ᵥ _ at H
  rw [RingHom.map_adjugate] at H
  exact H
#print axioms actual_C_is_adjugate_one
#print axioms actual_C_modq_adjugate
end RR1296D4B2ActualIntegralAdjUnique


