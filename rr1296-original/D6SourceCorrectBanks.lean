import D6SourceWeightRead
set_option linter.all false
set_option maxHeartbeats 650000
namespace AtlasD6SourceExactAudit
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore GammaActualUpperFinalChain D6PhysicalActualELiteral AtlasD6WeightedUpper AtlasD6PhaseUpper
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
theorem sourceG12_poly (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(D:Fin 10→PT)(Y:Fin 9→PT)
 (hD:(bankPoly φ d D).Monic)(hD9:(bankPoly φ d D).natDegree=9):
 bankPoly φ d (sourceG12 d raw q D Y)=upperG φ raw d q (bankPoly φ d D) (bankPoly φ d Y):=by
 have e:=actual_g_monic_bank φ raw d q (bankPoly φ d D) (bankPoly φ d Y) hD hD9
 exact bankPoly_eq_of_coeffs _ _ _ _ (e.natDegree_eq.trans_lt (by decide)) (sourceG12_value φ d raw hd q D Y hD hD9)
theorem sourceV33_poly (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(D:Fin 10→PT)
 (hD:(bankPoly φ d D).Monic)(hD9:(bankPoly φ d D).natDegree=9):
 bankPoly φ d (sourceV33 d raw q D)=bankPoly φ d (alphaBank raw)-(bankPoly φ d (alphaBank raw))%ₘ(bankPoly φ d D)+C (φ q)*bankPoly φ d (alphaTailBank raw):=by
 exact bankPoly_eq_of_coeffs _ _ _ _ (alphaV0_degree φ d raw q _ hD hD9) (sourceV33_value φ d raw hd q D hD hD9)
theorem sourceF_monic (negate:Bool)(φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(D:Fin 10→PT)(Y:Fin 9→PT)
 (hD:(bankPoly φ d D).Monic)(hD9:(bankPoly φ d D).natDegree=9):
 IsMonicOfDegree (bankPoly φ d (phaseFbank d negate (sourceG12 d raw q D Y))) 33:=by
 rw [phaseF_poly φ d hd,sourceG12_poly φ d raw hd q D Y hD hD9]
 exact actual_f_monic_bank _ (actual_g_monic_bank φ raw d q _ _ hD hD9) _
theorem sourceReadPhysicalUpper_equal (negate sg:Bool)(k:Nat) (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : PT) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (α : Fin 33→PT) (e : Fin 9→PT) (g : Fin 12→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (hf : (bankPoly φ d f).Monic) (hn : (bankPoly φ d f).natDegree=33) :
    readPhysicalUpper φ d (sourceWeightUpperTape negate sg k d raw q D f Ef α e g hn)=
      weightSemanticFields negate sg k φ d raw (value φ d q) (bankPoly φ d D) (bankPoly φ d f) (bankPoly φ d Ef)
      (bankPoly φ d α) (bankPoly φ d e) (bankPoly φ d g) hf hn := by
  have h := sourceWeightUpperTape_read negate sg k φ d raw hd q D f Ef α e g hD hD9 hf hn
  dsimp only at h
  let o := sourceWeightUpperTape negate sg k d raw q D f Ef α e g hn
  change ActualUpperResult.mk (value φ d o.N) (value φ d o.H) (value φ d o.S) (value φ d o.Z) (value φ d o.E)=_
  unfold weightSemanticFields
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
noncomputable def sourcePhysicalSameChartUpper (negate sg:Bool)(k:Nat) (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D : Fin 10→PT) (Y E : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9) : PhysicalUpper A :=
  let g := sourceG12 d raw q D Y
  let F := phaseFbank d negate g
  let w := physicalW9 d raw D Y
  let v := sourceV33 d raw q D
  let e := alphaTailBank raw
  let Ef := actualEfBank d D Y w E (pConst q)
  let hf := sourceF_monic negate φ d raw hd q D Y hD hD9
  sourceWeightUpperTape negate sg k d raw (pConst q) D F Ef v e g hf.natDegree_eq
theorem sourcePhysicalSameChartUpper_reads (negate sg:Bool)(k:Nat) (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D : Fin 10→PT) (Y E : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9) :
    readPhysicalUpper φ d (sourcePhysicalSameChartUpper negate sg k φ d raw hd q D Y E hD hD9)=
      weightedSameBankUpper (if sg then (-1:K) else 1) k φ d raw q (intPhase negate:K) (bankPoly φ d D) (bankPoly φ d Y) (bankPoly φ d E) hD hD9 := by
  let g := sourceG12 d raw q D Y
  let F := phaseFbank d negate g
  let w := physicalW9 d raw D Y
  let v := sourceV33 d raw q D
  let e := alphaTailBank raw
  let Ef := actualEfBank d D Y w E (pConst q)
  let hf := sourceF_monic negate φ d raw hd q D Y hD hD9
  let G := upperG φ raw d q (bankPoly φ d D) (bankPoly φ d Y)
  have hG : bankPoly φ d g=G := sourceG12_poly φ d raw hd q D Y hD hD9
  have hF : bankPoly φ d F=G^3-GammaActualUpperPE.Pe (intPhase negate:K) := by
    change bankPoly φ d (phaseFbank d negate g)=_
    rw [phaseF_poly φ d hd,hG]
  have hW := realW9_poly φ d raw hd q D Y hD hD9
  have hEf := actualEfBank_poly φ d hd D Y w E (pConst q) hD hD9
  simp only [value_const] at hEf
  rw [hW] at hEf
  have hv := sourceV33_poly φ d raw hd q D hD hD9
  have he := (realAlphaTail_read φ d raw D hD hD9).symm
  have h := sourceReadPhysicalUpper_equal negate sg k φ d raw hd (pConst q) D F Ef v e g hD hD9 hf.monic hf.natDegree_eq
  simp only [value_const] at h
  change readPhysicalUpper φ d (sourceWeightUpperTape negate sg k d raw (pConst q) D F Ef v e g hf.natDegree_eq)=_
  exact h.trans ((weightSemanticFields_congr negate sg k φ d raw (φ q) (bankPoly φ d D) _ _ _ _ _ _ _ _ _ _
    hf.monic hf.natDegree_eq _ _ hF hEf hv he hG).trans
      (weightSameBankUpper_semanticFields negate sg k φ d raw q _ _ _ hD hD9).symm)


#print axioms sourcePhysicalSameChartUpper_reads
end AtlasD6SourceExactAudit