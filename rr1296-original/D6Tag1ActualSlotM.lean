import D6Tag1ActualMatrixBanks
import D6Tag1LiteralUpperObs
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT
open GammaActualUpperRemainders GammaActualUpperSlots GammaActualUpperCoeffMatrix GammaActualQuotientMul
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
theorem tag1M_slot_read (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (hf : (bankPoly φ d f).Monic) (hf33 : (bankPoly φ d f).natDegree=33) :
    ((tag1M d D f Ef v e).map (value φ d)).submatrix slotCol slotCol=
      slotM (fun j : Fin 33=>(iterateRows (bankPoly φ d D) (bankPoly φ d f) (bankPoly φ d Ef)
        (bankPoly φ d v) (bankPoly φ d e) j.val).1) := by
  ext i j
  let k := slotCol j
  let s := tag1Rows d D f Ef v e k.val
  let t := iterateRows (bankPoly φ d D) (bankPoly φ d f) (bankPoly φ d Ef) (bankPoly φ d v) (bankPoly φ d e) k.val
  have ht : bankPoly φ d s.1=t.1 := (tag1Rows_values φ d hd D f Ef v e hD hD9 hf hf33 k.val).1
  have hm : value φ d (s.1 (slotCol i))=t.1.coeff (slotCol i).val := by
    rw [←ht]
    have h := bankTape_coeff φ d s.1 (slotCol i).val
    rw [bankTape,dif_pos (slotCol i).isLt] at h
    exact h
  simpa only [Matrix.submatrix_apply,Matrix.map_apply,tag1M,slotM,actualM,←slotColVal] using hm
def tag1MAdapt (d : Fin 364→A) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (v : Fin 33→PT) (e : Fin 9→PT) (n : Nat) (hn : n=33) : Matrix (Fin n) (Fin n) PT :=
  (tag1M d D f Ef v e).submatrix (Fin.cast hn) (Fin.cast hn)
theorem actualM_alphaMatrix (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (hf : (bankPoly φ d f).Monic) (hf33 : (bankPoly φ d f).natDegree=33) :
    (tag1MAdapt d D f Ef v e _ hf33).map (value φ d)=
      GammaUpperProductionCore.alphaMatrix (bankPoly φ d f) hf (mk (bankPoly φ d f) (bankPoly φ d v)) := by
  let g := bankPoly φ d f
  let α := mk g (bankPoly φ d v)
  have h := (tag1M_slot_read φ d hd D f Ef v e hD hD9 hf hf33).trans
    (slotM_actual_columns (bankPoly φ d D) g (bankPoly φ d Ef) (bankPoly φ d v) (bankPoly φ d e)
      hf hf33 ((bank_poly_deg φ d v).trans_lt (by decide :32<33)))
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
#print axioms actualM_alphaMatrix
end D6Tag1ActualUpperPorts


