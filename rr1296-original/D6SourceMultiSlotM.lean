import D6SourceMultiMatrixBanks
import D6Tag1LiteralUpperObs
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT
open GammaActualUpperRemainders GammaActualUpperSlots GammaActualUpperCoeffMatrix GammaActualQuotientMul
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (I) A
theorem genericM_slot_read (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT)
    (hD : (crtTapePoly φ d D).Monic) (hD9 : (crtTapePoly φ d D).natDegree=9)
    (hf : (crtTapePoly φ d f).Monic) (hf33 : (crtTapePoly φ d f).natDegree=33) :
    ((genericM d D f Ef v e).map (value φ d)).submatrix slotCol slotCol=
      slotM (fun j : Fin 33=>(iterateRows (crtTapePoly φ d D) (crtTapePoly φ d f) (crtTapePoly φ d Ef)
        (crtTapePoly φ d v) (crtTapePoly φ d e) j.val).1) := by
  ext i j
  let k := slotCol j
  let s := genericRows d D f Ef v e k.val
  let t := iterateRows (crtTapePoly φ d D) (crtTapePoly φ d f) (crtTapePoly φ d Ef) (crtTapePoly φ d v) (crtTapePoly φ d e) k.val
  have ht : crtTapePoly φ d s.1=t.1 := (genericRows_values φ d hd D f Ef v e hD hD9 hf hf33 k.val).1
  have hm : value φ d (s.1 (slotCol i))=t.1.coeff (slotCol i).val := by
    rw [←ht]
    have h := generalBankTape_coeff φ d s.1 (slotCol i).val
    rw [generalBankTape,dif_pos (slotCol i).isLt] at h
    exact h
  simpa only [Matrix.submatrix_apply,Matrix.map_apply,genericM,slotM,actualM,←slotColVal] using hm
def genericMAdapt (d : I→A) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (v : Fin 33→PT) (e : Fin 9→PT) (n : Nat) (hn : n=33) : Matrix (Fin n) (Fin n) PT :=
  (genericM d D f Ef v e).submatrix (Fin.cast hn) (Fin.cast hn)
theorem genericM_alphaMatrix (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT)
    (hD : (crtTapePoly φ d D).Monic) (hD9 : (crtTapePoly φ d D).natDegree=9)
    (hf : (crtTapePoly φ d f).Monic) (hf33 : (crtTapePoly φ d f).natDegree=33) :
    (genericMAdapt d D f Ef v e _ hf33).map (value φ d)=
      GammaUpperProductionCore.alphaMatrix (crtTapePoly φ d f) hf (mk (crtTapePoly φ d f) (crtTapePoly φ d v)) := by
  let g := crtTapePoly φ d f
  let α := mk g (crtTapePoly φ d v)
  have h := (genericM_slot_read φ d hd D f Ef v e hD hD9 hf hf33).trans
    (slotM_actual_columns (crtTapePoly φ d D) g (crtTapePoly φ d Ef) (crtTapePoly φ d v) (crtTapePoly φ d e)
      hf hf33 ((general_bank_poly_deg φ d v).trans_lt (by decide :32<33)))
  ext x y
  let i := (slotEquiv g hf33).symm x
  let j := (slotEquiv g hf33).symm y
  have hi : slotCol i=Fin.cast hf33 x := by
    apply Fin.ext
    have e := congrArg Fin.val ((slotEquiv g hf33).apply_symm_apply x)
    exact e
  have hj : slotCol j=Fin.cast hf33 y := by
    apply Fin.ext
    have e := congrArg Fin.val ((slotEquiv g hf33).apply_symm_apply y)
    exact e
  have e := congrFun (congrFun h i) j
  simp only [Matrix.submatrix_apply,hi,hj,Equiv.apply_symm_apply,i,j] at e
  exact e
#print axioms genericM_alphaMatrix
end AtlasD6SourceMultiCRT



