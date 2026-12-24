import D6SourceMultiMatrixBanks
import D6LiteralAdjMV
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6LiteralAdjMV D6Tag1ActualCRT
open GammaActualUpperRemainders GammaActualUpperSlots GammaActualUpperCoeffMatrix GammaActualUpperFinalChain
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (I) A
theorem genericN_slot_read (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT)
    (hD : (crtTapePoly φ d D).Monic) (hD9 : (crtTapePoly φ d D).natDegree=9)
    (hf : (crtTapePoly φ d f).Monic) (hf33 : (crtTapePoly φ d f).natDegree=33) :
    ((genericN d D f Ef v e).map (value φ d)).submatrix slotCol slotCol=
     slotN (fun j : Fin 33=>(iterateRows (crtTapePoly φ d D) (crtTapePoly φ d f) (crtTapePoly φ d Ef)
        (crtTapePoly φ d v) (crtTapePoly φ d e) j.val).1)
      (fun j : Fin 33=>(iterateRows (crtTapePoly φ d D) (crtTapePoly φ d f) (crtTapePoly φ d Ef)
        (crtTapePoly φ d v) (crtTapePoly φ d e) j.val).2) := by
  ext i j
  let k := slotCol j
  have hs := genericRows_values φ d hd D f Ef v e hD hD9 hf hf33 k.val
  dsimp only at hs
  let s := genericRows d D f Ef v e k.val
  let t := iterateRows (crtTapePoly φ d D) (crtTapePoly φ d f) (crtTapePoly φ d Ef) (crtTapePoly φ d v) (crtTapePoly φ d e) k.val
  have hJ : Sum.elim (fun x : Fin 9=>x.val) (fun x : Fin 24=>9+x.val) j=k.val := (slotColVal j).symm
  cases i with
  | inl i =>
    simp only [Matrix.submatrix_apply,Matrix.map_apply,genericN,slotN,actualN,Sum.elim_inl,slotColVal,GammaActualUpperCoeffMatrix.oldIndex,dif_pos i.isLt]
    rw [hJ]
    change value φ d (s.2 i)=t.2.coeff i.val
    rw [←hs.2]
    simpa [generalBankTape,i.isLt] using generalBankTape_coeff φ d s.2 i.val
  | inr i =>
    simp only [Matrix.submatrix_apply,Matrix.map_apply,genericN,slotN,actualN,Sum.elim_inr,slotColVal,GammaActualUpperCoeffMatrix.oldIndex,dif_neg (by omega : ¬9+i.val<9)]
    rw [hJ]
    change value φ d (s.1 (slotCol (Sum.inr i)))=t.1.coeff (9+i.val)
    rw [←hs.1]
    have hi : slotCol (Sum.inr i) = (⟨9+i.val,by omega⟩ : Fin 33) := by
      apply Fin.ext
      exact slotColVal (Sum.inr i)
    rw [hi]
    simpa only [generalBankTape,dif_pos (by omega : 9+i.val<33)] using generalBankTape_coeff φ d s.1 (9+i.val)
noncomputable def genericPhysicalSlotN (d : I→A) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (v : Fin 33→PT) (e : Fin 9→PT) : PT :=
  let N := genericN d D f Ef v e
  (adjmvPort d N (fun _=>pConst 0)).1
theorem genericPhysical_slotN_read (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT)
    (hD : (crtTapePoly φ d D).Monic) (hD9 : (crtTapePoly φ d D).natDegree=9)
    (hf : (crtTapePoly φ d f).Monic) (hf33 : (crtTapePoly φ d f).natDegree=33) :
    value φ d (genericPhysicalSlotN d D f Ef v e)=
      slotDet (crtTapePoly φ d D) (crtTapePoly φ d f) (crtTapePoly φ d Ef) (crtTapePoly φ d v) (crtTapePoly φ d e) := by
  let N := genericN d D f Ef v e
  unfold genericPhysicalSlotN
  dsimp only
  rw [actual_det_literal,actual_det_port_formal φ d _ _ (maxMat_ge N) hd]
  rw [←det_submatrix_equiv_self slotCol,genericN_slot_read φ d hd _ _ _ _ _ hD hD9 hf hf33]
  rfl
#print axioms genericN_slot_read
#print axioms genericPhysical_slotN_read
end AtlasD6SourceMultiCRT






