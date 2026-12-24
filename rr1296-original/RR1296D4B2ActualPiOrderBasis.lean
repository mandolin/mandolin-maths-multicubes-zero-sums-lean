import RR1296D4B2ActualPiOrderMul
import RR1296D4B2PrimitiveBarRow
namespace RR1296D4B2ActualPiOrderBasis
open AtlasIntegralBasis RR1296D4B2ActualPiOrderMul Matrix Module
open scoped BigOperators
variable {O:Type*} [CommRing O]
lemma actual_eval_basis (B:Basis (Fin 6) ℤ O) (p:O) (hB:∀i,B i=p^i.val) (x:Fin 6→ℤ) : piEval p x=B.equivFun.symm x := by
  rw [Basis.equivFun_symm_apply]
  unfold piEval
  simp [hB,zsmul_eq_mul]
lemma actual_source_basis_repr (B:Basis (Fin 6) ℤ O) (p:O) (hB:∀i,B i=p^i.val) (x:Fin 6→ℤ) : B.equivFun (piEval p x)=x := (congrArg B.equivFun (actual_eval_basis B p hB x)).trans (B.equivFun.apply_symm_apply x)
lemma actual_newMat_is_lmul (B:Basis (Fin 6) ℤ O) (p:O) (hB:∀i,B i=p^i.val) (hp:p^6+2*p^3+2=0) (x:Fin 6→ℤ) :
    newMat x=LinearMap.toMatrix B B (Algebra.lmul ℤ O (piEval p x)) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change newMul x (Pi.single j 1) i=B.repr (piEval p x*B j) i
  have E:piEval p (Pi.single j 1)=B j := by
    unfold piEval
    rw [Finset.sum_eq_single j]
    · simp [hB]
    · intro i _ hi; simp [Pi.single_apply,hi,Ne.symm hi]
    · simp
  rw [←E,←piEval_newMul p hp,←Basis.equivFun_apply,actual_source_basis_repr B p hB]
lemma actual_newMat_norm (B:Basis (Fin 6) ℤ O) (p:O) (hB:∀i,B i=p^i.val) (hp:p^6+2*p^3+2=0) (x:Fin 6→ℤ) :
    (newMat x).det=Algebra.norm ℤ (piEval p x) := by
  letI:=Module.Free.of_basis B
  letI:=Module.Finite.of_basis B
  rw [actual_newMat_is_lmul B p hB hp,LinearMap.det_toMatrix,Algebra.norm_apply]
lemma actual_source_row (B:Basis (Fin 6) ℤ O) (p:O) (hB:∀i,B i=p^i.val) (phi x:Fin 6→ℤ) :
    AtlasSix.dot6 phi x=∑ i,phi i*B.repr (piEval p x) i := by
  simp only [AtlasSix.dot6,←Basis.equivFun_apply,actual_source_basis_repr B p hB]
#print axioms actual_newMat_is_lmul
#print axioms actual_newMat_norm
#print axioms actual_source_row
end RR1296D4B2ActualPiOrderBasis


