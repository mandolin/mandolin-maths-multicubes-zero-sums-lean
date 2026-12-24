import D6SourceMultiJAt
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open D6Tag1ActualUpperPorts D6LiteralTapes Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT GammaUpperProductionCore
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (I) A
noncomputable def genericRawK (d : I→A) (f : Fin 34→PT) {n : Nat} (hn : n=33)
    (M : Matrix (Fin n) (Fin n) PT) (p : Fin n→PT) {w : Nat} (a : Fin (w+1)→PT) (j : Nat) : PT :=
  let v := upperAdjRow d M p
  let h := v ⟨0,by omega⟩
  let b := sourceDot d v (genericShortReadTape a n)
  literalPD d h b (genericJAt d f hn M p a) j
theorem genericRawK_value (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (Ef : Fin 9→PT) (e : Fin 9→PT)
    (hD : (crtTapePoly φ d D).Monic) (hD9 : (crtTapePoly φ d D).natDegree=9)
    (f : Fin 34→PT) (hf : (crtTapePoly φ d f).Monic) (hn : (crtTapePoly φ d f).natDegree=33)
    (α : AdjoinRoot (crtTapePoly φ d f)) (M : Matrix (Fin (crtTapePoly φ d f).natDegree) (Fin (crtTapePoly φ d f).natDegree) PT)
    (p : Fin (crtTapePoly φ d f).natDegree→PT) (hM : M.map (value φ d)=alphaMatrix (crtTapePoly φ d f) hf α)
    {w : Nat} (a : Fin (w+1)→PT) (hw : w<33) (j : Nat) :
    value φ d (genericRawK d f hn M p a j)=
      powerdiff (crtTapePoly φ d f) hf α (value φ d ∘ p) (mk (crtTapePoly φ d f) (crtTapePoly φ d a)) j := by
  unfold genericRawK
  exact literalPD_value φ d hd (crtTapePoly φ d f) hf α _ _ _ _ _
    (actual_H_from_v0 φ d hd (crtTapePoly φ d f) hf (by omega) α M p ⟨0,by omega⟩ hM (true_repr_one (crtTapePoly φ d f) hf hn))
    (genericDirectShortRead φ d hd (crtTapePoly φ d f) hf hn α M p hM a hw)
    (genericJAt_value φ d hd D Ef e hD hD9 f hf hn α M p hM a hw) j
#print axioms genericRawK_value
end AtlasD6SourceMultiCRT


