import RR1296D4B2ActualCenteredOrderMul
import RR1296D4B2ActualPiOrderBasis
namespace RR1296D4B2ActualCenteredOrderBasis
open AtlasMaskTensor RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualPiOrderMul Matrix Module
open scoped BigOperators
variable {O:Type*} [CommRing O]
lemma centerEval_basis (B:Basis (Fin 16 × Fin 6) ℤ O) (p:O) (z:Fin 4→O) (hB:∀i,B i=p^i.2.val*centerMon z i.1) (a:TapeInt) : centerEval p z a=B.equivFun.symm (fun i=>a i.1 i.2) := by
  rw [Basis.equivFun_symm_apply]
  unfold centerEval piEval
  simp only [Fintype.sum_prod_type,Finset.sum_mul,hB,zsmul_eq_mul,mul_assoc]
lemma centerEval_repr (B:Basis (Fin 16 × Fin 6) ℤ O) (p:O) (z:Fin 4→O) (hB:∀i,B i=p^i.2.val*centerMon z i.1) (a:TapeInt) : B.equivFun (centerEval p z a)=fun i=>a i.1 i.2 := (congrArg B.equivFun (centerEval_basis B p z hB a)).trans (B.equivFun.apply_symm_apply _)
def centerUnit (j:Fin 16 × Fin 6) : TapeInt := fun a b=>if (a,b)=j then 1 else 0
noncomputable def centerMat (s:Fin 4→ℤ) (a:TapeInt) : Matrix (Fin 16 × Fin 6) (Fin 16 × Fin 6) ℤ := fun i j=>centerConvInt s a (centerUnit j) i.1 i.2
lemma centerUnit_repr (j:Fin 16 × Fin 6) : (fun i:Fin 16 × Fin 6=>centerUnit j i.1 i.2)=Pi.single j 1 := by
  funext i; simp [centerUnit,Pi.single_apply,eq_comm]
lemma centerEval_unit (B:Basis (Fin 16 × Fin 6) ℤ O) (p:O) (z:Fin 4→O) (hB:∀i,B i=p^i.2.val*centerMon z i.1) (j:Fin 16 × Fin 6) : centerEval p z (centerUnit j)=B j := by
  rw [centerEval_basis B p z hB,centerUnit_repr,Basis.equivFun_symm_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_apply,hi,Ne.symm hi]
  · simp
lemma centerMat_lmul (B:Basis (Fin 16 × Fin 6) ℤ O) (p:O) (z:Fin 4→O) (hB:∀i,B i=p^i.2.val*centerMon z i.1) (hp:p^6+2*p^3+2=0) (s:Fin 4→ℤ) (hz:∀j,z j^2=z j+s j) (a:TapeInt) : centerMat s a=LinearMap.toMatrix B B (Algebra.lmul ℤ O (centerEval p z a)) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change centerConvInt s a (centerUnit j) i.1 i.2=B.repr (centerEval p z a*B j) i
  rw [←centerEval_unit B p z hB j,←centerEval_mul p hp s z hz,←Basis.equivFun_apply,centerEval_repr B p z hB]
lemma centerMat_norm (B:Basis (Fin 16 × Fin 6) ℤ O) (p:O) (z:Fin 4→O) (hB:∀i,B i=p^i.2.val*centerMon z i.1) (hp:p^6+2*p^3+2=0) (s:Fin 4→ℤ) (hz:∀j,z j^2=z j+s j) (a:TapeInt) : (centerMat s a).det=Algebra.norm ℤ (centerEval p z a) := by
  letI:=Module.Free.of_basis B
  letI:=Module.Finite.of_basis B
  rw [centerMat_lmul B p z hB hp s hz,LinearMap.det_toMatrix,Algebra.norm_apply]
#print axioms centerMat_lmul
#print axioms centerMat_norm
end RR1296D4B2ActualCenteredOrderBasis

