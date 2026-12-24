import D6Tag1LiteralUpperObs
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Matrix D6FormalActualPorts D6LiteralAdjMV GammaActualDetJac35
variable {I A K : Type*} [CommRing A] [Nontrivial A] [Field K] [Fintype I]
def literalJacBlocks {n : Nat} (M : Matrix (Fin n) (Fin n) (Port I A))
    (x e phi phiy : Fin n→Port I A) : Matrix (Fin n⊕Fin 2) (Fin n⊕Fin 2) (Port I A) :=
  Matrix.fromBlocks M (fun i j=>if j=0 then x i else e i)
    (fun i j=>if i=0 then phi j else phiy j) (fun _ _=>pConst 0)
def literalJacArray {n : Nat} (M : Matrix (Fin n) (Fin n) (Port I A))
    (x e phi phiy : Fin n→Port I A) : Matrix (Fin (n+2)) (Fin (n+2)) (Port I A) :=
  (literalJacBlocks M x e phi phiy).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
noncomputable def literalJacPort (d : I→A) {n : Nat} (M : Matrix (Fin n) (Fin n) (Port I A))
    (x e phi phiy : Fin n→Port I A) : Port I A :=
  (adjmvPort d (literalJacArray M x e phi phiy) (fun _=>pConst 0)).1
theorem literalJacBlocks_value (φ : A→+*K) (d : I→A) {n : Nat} (M : Matrix (Fin n) (Fin n) (Port I A))
    (x e phi phiy : Fin n→Port I A) :
    (literalJacBlocks M x e phi phiy).map (value φ d) =
    Matrix.fromBlocks (M.map (value φ d))
      (bcols (value φ d ∘ x) (value φ d ∘ e))
      (crows (value φ d ∘ phi) (value φ d ∘ phiy)) 0 := by
  ext i j
  cases i <;> cases j <;> simp [literalJacBlocks,Matrix.fromBlocks,bcols,crows,value_const,apply_ite] <;> split_ifs <;> simp_all
theorem literalJac_value (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    {n : Nat} (M : Matrix (Fin n) (Fin n) (Port I A)) (x e phi phiy : Fin n→Port I A) :
    value φ d (literalJacPort d M x e phi phiy)=
      actualDetJac (M.map (value φ d)) (value φ d ∘ x) (value φ d ∘ e) (value φ d ∘ phi) (value φ d ∘ phiy) := by
  unfold literalJacPort
  rw [actual_det_literal,actual_det_port_formal φ d _ _ (maxMat_ge _) hd]
  change (((literalJacBlocks M x e phi phiy).map (value φ d)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).det=_
  rw [det_submatrix_equiv_self,literalJacBlocks_value φ d]
  rfl
#print axioms literalJac_value
end D6Tag1ActualUpperPorts



