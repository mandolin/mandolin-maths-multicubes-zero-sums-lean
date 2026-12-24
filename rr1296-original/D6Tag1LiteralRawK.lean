import D6Tag1LiteralJAt
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT GammaUpperProductionCore
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
noncomputable def literalRawK (d : Fin 364→A) (f : Fin 34→PT) {n : Nat} (hn : n=33)
    (M : Matrix (Fin n) (Fin n) PT) (p : Fin n→PT) {w : Nat} (a : Fin (w+1)→PT) (j : Nat) : PT :=
  let v := upperAdjRow d M p
  let h := v ⟨0,by omega⟩
  let b := sourceDot d v (shortReadTape a n)
  literalPD d h b (literalJAt d f hn M p a) j
theorem literalRawK_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (Ef : Fin 9→PT) (e : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (f : Fin 34→PT) (hf : (bankPoly φ d f).Monic) (hn : (bankPoly φ d f).natDegree=33)
    (α : AdjoinRoot (bankPoly φ d f)) (M : Matrix (Fin (bankPoly φ d f).natDegree) (Fin (bankPoly φ d f).natDegree) PT)
    (p : Fin (bankPoly φ d f).natDegree→PT) (hM : M.map (value φ d)=alphaMatrix (bankPoly φ d f) hf α)
    {w : Nat} (a : Fin (w+1)→PT) (hw : w<33) (j : Nat) :
    value φ d (literalRawK d f hn M p a j)=
      powerdiff (bankPoly φ d f) hf α (value φ d ∘ p) (mk (bankPoly φ d f) (bankPoly φ d a)) j := by
  unfold literalRawK
  exact literalPD_value φ d hd (bankPoly φ d f) hf α _ _ _ _ _
    (actual_H_from_v0 φ d hd (bankPoly φ d f) hf (by omega) α M p ⟨0,by omega⟩ hM (true_repr_one (bankPoly φ d f) hf hn))
    (directShortRead φ d hd (bankPoly φ d f) hf hn α M p hM a hw)
    (literalJAt_value φ d hd D Ef e hD hD9 f hf hn α M p hM a hw) j
#print axioms literalRawK_value
end D6Tag1ActualUpperPorts

