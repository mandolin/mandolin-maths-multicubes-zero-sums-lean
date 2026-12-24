import D6SourceMultiSlotM
import D6Tag1LiteralUpperObs
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open D6Tag1ActualUpperPorts D6LiteralTapes Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT GammaUpperProductionCore GammaActualQuotientMul
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (I) A
def genericColsStep (d : I→A) (f : Fin 34→PT) (v : Fin 33→PT) : Nat→Fin 33→PT
  | 0 => v
  | n+1 => generalVStep d f (genericColsStep d f v n)
theorem genericColsStep_M (d : I→A) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (v : Fin 33→PT) (e : Fin 9→PT) (n : Nat) :
    genericColsStep d f v n=(genericRows d D f Ef v e n).1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [genericColsStep,genericRows,ih]
def genericCols (d : I→A) (f : Fin 34→PT) (v : Fin 33→PT) {n : Nat} (hn : n=33) :
    Matrix (Fin n) (Fin n) PT := fun i j => genericColsStep d f v j.val (Fin.cast hn i)
theorem genericCols_read (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT)
    (hD : (crtTapePoly φ d D).Monic) (hD9 : (crtTapePoly φ d D).natDegree=9)
    (hf : (crtTapePoly φ d f).Monic) (hn : (crtTapePoly φ d f).natDegree=33) :
    (genericCols d f v hn).map (value φ d)=matQ (crtTapePoly φ d f) hf (mk (crtTapePoly φ d f) (crtTapePoly φ d v)) := by
  have he : genericCols d f v hn=genericMAdapt d D f Ef v e _ hn := by
    funext i j
    exact congrFun (genericColsStep_M d D f Ef v e j.val) (Fin.cast hn i)
  rw [he]
  exact genericM_alphaMatrix φ d hd D f Ef v e hD hD9 hf hn
def genericPhiY (d : I→A) {n : Nat} (phi : Fin n→PT) (V : Matrix (Fin n) (Fin n) PT)
    (j : Fin n) : PT := sourceDot d phi (fun i=>V i j)
theorem genericPhiY_read (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    {n : Nat} (phi : Fin n→PT) (V : Matrix (Fin n) (Fin n) PT) :
    value φ d ∘ genericPhiY d phi V = (value φ d ∘ phi) ᵥ* (V.map (value φ d)) := by
  funext j
  exact sourceDot_value φ d hd phi (fun i=>V i j)
#print axioms genericCols_read
#print axioms genericPhiY_read
end AtlasD6SourceMultiCRT



