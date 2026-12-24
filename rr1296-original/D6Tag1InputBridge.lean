
import D6Tag1ActualFibre
import D6FRawAST
set_option linter.all false
namespace D6Tag1InputBridge
open D6FormalActualPorts GammaActualRawAST.IntegralTower137
variable {I A K : Type*} [Fintype I] [CommRing A] [Field K]
def adopt (p : GammaActualRawAST.Port I A) : D6FormalActualPorts.Port I A := ⟨p.num,p.den⟩
def first137 (raw : Fin 364→A) (k : Fin 137) : A := raw ⟨k.val,by omega⟩
def actual_lower_input (d raw : Fin 364→A) (k : Fin 137) : D6FormalActualPorts.Port (Fin 364) A :=
  adopt ((actualGate k).run d (first137 raw))
theorem same_364_lower_input (d raw : Fin 364→A) (k : Fin 137) :
    actual_lower_input d raw k=pConst (inputEmbed (first137 raw) k) := by
  unfold actual_lower_input
  rw [raw137_entry_exact]
  rfl
theorem same_364_lower_value (φ : A→+*K) (d raw : Fin 364→A) (k : Fin 137) :
    value φ d (actual_lower_input d raw k)=φ (inputEmbed (first137 raw) k) := by
  rw [same_364_lower_input,value_const]
theorem cleared_one_literal (d : I→A) (N H S Z E : GammaActualRawAST.Port I A) :
    let b := fun i=>H.den i+S.den i+Z.den i+E.den i+N.den i
    GammaActualRawAST.clearData d (fun _ : Fin 1=>N) (fun _=>1) H S Z E =
      (N.num,flat d (adopt H) b,flat d (adopt S) b,
          flat d (adopt Z) (fun i=>b i*2),flat d (adopt E) (fun i=>b i*6-N.den i)) := by
  simp [GammaActualRawAST.clearData,Fin.prod_univ_one,Fin.sum_univ_one,flat,adopt,
    GammaActualRawAST.flat,GammaActualRawAST.imult,m]
theorem cleared_one_terminal (φ : A→+*K) (hi : Function.Injective φ) (d : I→A)
    (hd : ∀i,φ (d i)≠0) (N H S Z E : GammaActualRawAST.Port I A)
    (h : 4*value φ d (adopt Z)^3-value φ d (adopt S)^6+
         value φ d (adopt H)^6=value φ d (adopt N)*value φ d (adopt E)) :
    let o := GammaActualRawAST.clearData d (fun _ : Fin 1=>N) (fun _=>1) H S Z E
    4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2 := by
  dsimp only
  rw [cleared_one_literal]
  exact actual_leaf_clear_formal φ hi d hd (adopt N) (adopt H) (adopt S) (adopt Z) (adopt E) h
#print axioms same_364_lower_input
#print axioms cleared_one_terminal
end D6Tag1InputBridge
