import D6Tag1ActualMatrixBanks
import D6LiteralAdjMV
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6LiteralAdjMV D6Tag1ActualCRT
open GammaActualUpperRemainders GammaActualUpperSlots GammaActualUpperCoeffMatrix GammaActualUpperFinalChain
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
theorem tag1N_slot_read (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (hf : (bankPoly φ d f).Monic) (hf33 : (bankPoly φ d f).natDegree=33) :
    ((tag1N d D f Ef v e).map (value φ d)).submatrix slotCol slotCol=
     slotN (fun j : Fin 33=>(iterateRows (bankPoly φ d D) (bankPoly φ d f) (bankPoly φ d Ef)
        (bankPoly φ d v) (bankPoly φ d e) j.val).1)
      (fun j : Fin 33=>(iterateRows (bankPoly φ d D) (bankPoly φ d f) (bankPoly φ d Ef)
        (bankPoly φ d v) (bankPoly φ d e) j.val).2) := by
  ext i j
  let k := slotCol j
  have hs := tag1Rows_values φ d hd D f Ef v e hD hD9 hf hf33 k.val
  dsimp only at hs
  let s := tag1Rows d D f Ef v e k.val
  let t := iterateRows (bankPoly φ d D) (bankPoly φ d f) (bankPoly φ d Ef) (bankPoly φ d v) (bankPoly φ d e) k.val
  have hJ : Sum.elim (fun x : Fin 9=>x.val) (fun x : Fin 24=>9+x.val) j=k.val := (slotColVal j).symm
  cases i with
  | inl i =>
    simp only [Matrix.submatrix_apply,Matrix.map_apply,tag1N,slotN,actualN,Sum.elim_inl,slotColVal,GammaActualUpperCoeffMatrix.oldIndex,dif_pos i.isLt]
    rw [hJ]
    change value φ d (s.2 i)=t.2.coeff i.val
    rw [←hs.2]
    simpa [bankTape,i.isLt] using bankTape_coeff φ d s.2 i.val
  | inr i =>
    simp only [Matrix.submatrix_apply,Matrix.map_apply,tag1N,slotN,actualN,Sum.elim_inr,slotColVal,GammaActualUpperCoeffMatrix.oldIndex,dif_neg (by omega : ¬9+i.val<9)]
    rw [hJ]
    change value φ d (s.1 (slotCol (Sum.inr i)))=t.1.coeff (9+i.val)
    rw [←hs.1]
    have hi : slotCol (Sum.inr i) = (⟨9+i.val,by omega⟩ : Fin 33) := by
      apply Fin.ext
      exact slotColVal (Sum.inr i)
    rw [hi]
    simpa only [bankTape,dif_pos (by omega : 9+i.val<33)] using bankTape_coeff φ d s.1 (9+i.val)
noncomputable def physicalSlotN (d : Fin 364→A) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (v : Fin 33→PT) (e : Fin 9→PT) : PT :=
  let N := tag1N d D f Ef v e
  (adjmvPort d N (fun _=>pConst 0)).1
theorem physical_slotN_read (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (hf : (bankPoly φ d f).Monic) (hf33 : (bankPoly φ d f).natDegree=33) :
    value φ d (physicalSlotN d D f Ef v e)=
      slotDet (bankPoly φ d D) (bankPoly φ d f) (bankPoly φ d Ef) (bankPoly φ d v) (bankPoly φ d e) := by
  let N := tag1N d D f Ef v e
  unfold physicalSlotN
  dsimp only
  rw [actual_det_literal,actual_det_port_formal φ d _ _ (maxMat_ge N) hd]
  rw [←det_submatrix_equiv_self slotCol,tag1N_slot_read φ d hd _ _ _ _ _ hD hD9 hf hf33]
  rfl
#print axioms tag1N_slot_read
#print axioms physical_slotN_read
end D6Tag1ActualUpperPorts





