import D6Tag1PhysicalCertifiedFields
import D6Tag1ClearNormal
set_option linter.all false
set_option maxHeartbeats 650000
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT GammaActualUpperCRT
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def readUnaltered (p : PT) : GammaActualRawAST.Port (Fin 364) A := ⟨p.num,p.den⟩
noncomputable def physicalSameChartUpper (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D : Fin 10→PT) (Y E : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9) : PhysicalUpper A :=
  let g := physicalG12 d raw q D Y
  let F := fTag1Bank d g
  let w := physicalW9 d raw D Y
  let v := physicalV33 d raw q D
  let e := alphaTailBank raw
  let Ef := actualEfBank d D Y w E (pConst q)
  let hf := realTag1_f33 φ d raw hd q D Y hD hD9
  physicalUpperTape d raw (pConst q) D F Ef v e g hf.natDegree_eq
theorem physicalSameChartUpper_reads (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D : Fin 10→PT) (Y E : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9) :
    readPhysicalUpper φ d (physicalSameChartUpper φ d raw hd q D Y E hD hD9)=
      sameBankUpper φ d raw q 1 (bankPoly φ d D) (bankPoly φ d Y) (bankPoly φ d E) hD hD9 := by
  let g := physicalG12 d raw q D Y
  let F := fTag1Bank d g
  let w := physicalW9 d raw D Y
  let v := physicalV33 d raw q D
  let e := alphaTailBank raw
  let Ef := actualEfBank d D Y w E (pConst q)
  let hf := realTag1_f33 φ d raw hd q D Y hD hD9
  let G := upperG φ raw d q (bankPoly φ d D) (bankPoly φ d Y)
  have hG : bankPoly φ d g=G := realG12_poly φ d raw hd q D Y hD hD9
  have hF : bankPoly φ d F=G^3-GammaActualUpperPE.Pe 1 := by
    change bankPoly φ d (fTag1Bank d g)=_
    rw [physical_fBank_poly φ d hd,hG]
  have hW := realW9_poly φ d raw hd q D Y hD hD9
  have hEf := actualEfBank_poly φ d hd D Y w E (pConst q) hD hD9
  simp only [value_const] at hEf
  rw [hW] at hEf
  have hv := realV33_poly φ d raw hd q D hD hD9
  have he := (realAlphaTail_read φ d raw D hD hD9).symm
  have h := readPhysicalUpper_equal φ d raw hd (pConst q) D F Ef v e g hD hD9 hf.monic hf.natDegree_eq
  simp only [value_const] at h
  change readPhysicalUpper φ d (physicalUpperTape d raw (pConst q) D F Ef v e g hf.natDegree_eq)=_
  exact h.trans ((semanticFields_congr φ d raw (φ q) (bankPoly φ d D) _ _ _ _ _ _ _ _ _ _
    hf.monic hf.natDegree_eq _ _ hF hEf hv he hG).trans
      (sameBankUpper_semanticFields φ d raw q _ _ _ hD hD9).symm)
theorem actualTag1_upper_clear_same_chart
    (φ : A→+*K) (hi : Function.Injective φ) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D : Fin 10→PT) (Y E : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (h274 : d 274=ctrEta raw+ctrXi raw*q)
    (hY : ((bankPoly φ d Y)^3-GammaActualUpperPE.Pe (1:K))%ₘ(bankPoly φ d D)=C (φ q)*bankPoly φ d E) :
    let P := physicalSameChartUpper φ d raw hd q D Y E hD hD9
    let o := tag1Normal raw (tag1Clear d (readUnaltered P.N) (readUnaltered P.H) (readUnaltered P.S) (readUnaltered P.Z) (readUnaltered P.E))
    o.1=P.N.num ∧ 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2 := by
  let P := physicalSameChartUpper φ d raw hd q D Y E hD hD9
  have hb := certified_same_bank_upper φ d raw hd q (1:K) (by simp) _ _ _ hD hD9 h274 hY
  dsimp only at hb
  rw [←physicalSameChartUpper_reads φ d raw hd q D Y E hD hD9] at hb
  exact sameTag1ClearNormal φ hi d raw hd _ _ _ _ _ hb
#print axioms physicalSameChartUpper_reads
#print axioms actualTag1_upper_clear_same_chart
end D6Tag1ActualUpperPorts

