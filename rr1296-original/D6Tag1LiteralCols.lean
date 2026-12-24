import D6Tag1LiteralHsw
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT GammaUpperProductionCore GammaActualQuotientMul
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def actualColsStep (d : Fin 364→A) (f : Fin 34→PT) (v : Fin 33→PT) : Nat→Fin 33→PT
  | 0 => v
  | n+1 => vStepTag1 d f (actualColsStep d f v n)
theorem actualColsStep_M (d : Fin 364→A) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (v : Fin 33→PT) (e : Fin 9→PT) (n : Nat) :
    actualColsStep d f v n=(tag1Rows d D f Ef v e n).1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [actualColsStep,tag1Rows,ih]
def actualCols (d : Fin 364→A) (f : Fin 34→PT) (v : Fin 33→PT) {n : Nat} (hn : n=33) :
    Matrix (Fin n) (Fin n) PT := fun i j => actualColsStep d f v j.val (Fin.cast hn i)
theorem actualCols_read (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (hf : (bankPoly φ d f).Monic) (hn : (bankPoly φ d f).natDegree=33) :
    (actualCols d f v hn).map (value φ d)=matQ (bankPoly φ d f) hf (mk (bankPoly φ d f) (bankPoly φ d v)) := by
  have he : actualCols d f v hn=tag1MAdapt d D f Ef v e _ hn := by
    funext i j
    exact congrFun (actualColsStep_M d D f Ef v e j.val) (Fin.cast hn i)
  rw [he]
  exact actualM_alphaMatrix φ d hd D f Ef v e hD hD9 hf hn
def actualPhiY (d : Fin 364→A) {n : Nat} (phi : Fin n→PT) (V : Matrix (Fin n) (Fin n) PT)
    (j : Fin n) : PT := sourceDot d phi (fun i=>V i j)
theorem actualPhiY_read (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    {n : Nat} (phi : Fin n→PT) (V : Matrix (Fin n) (Fin n) PT) :
    value φ d ∘ actualPhiY d phi V = (value φ d ∘ phi) ᵥ* (V.map (value φ d)) := by
  funext j
  exact sourceDot_value φ d hd phi (fun i=>V i j)
#print axioms actualCols_read
#print axioms actualPhiY_read
end D6Tag1ActualUpperPorts


