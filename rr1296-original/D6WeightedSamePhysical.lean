import D6WeightedSameBank
import D6PhaseUpperClear
set_option linter.all false
set_option maxHeartbeats 650000
namespace AtlasD6WeightedUpper
open AtlasD6PhaseUpper Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore GammaActualUpperFinalChain GammaActualUpperCRT D6PhysicalActualELiteral
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
noncomputable def weightSemanticFields (negate sg:Bool)(k:Nat) (φ : A→+*K) (d raw : Fin 364→A) (q : K)
    (D F Ef v e g : K[X]) (hf : F.Monic) (hn : F.natDegree=33) : ActualUpperResult K :=
  let V := (mk F v)^(k+1)
  let p := fun i : Fin F.natDegree=>value φ d (phiBank raw (Fin.cast hn i))
  let x := mk F (C (intPhase negate:K)+C 18*X)
  let G := mk F g
  let H := obs F hf V p 1
  let S := obs F hf V p x
  let W := obs F hf V p G
  ⟨(if sg then (-1:K) else 1)*slotDet D F Ef v e,H,S,3*H*W,(108*H^3*powerdiff F hf V p G 2-powerdiff F hf V p x 5)*(q^9*(if sg then (-1:K) else 1))^(k+1)⟩
theorem weightReadPhysicalUpper_equal (negate sg:Bool)(k:Nat) (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : PT) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (α : Fin 33→PT) (e : Fin 9→PT) (g : Fin 12→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (hf : (bankPoly φ d f).Monic) (hn : (bankPoly φ d f).natDegree=33) :
    readPhysicalUpper φ d (weightUpperTape negate sg k d raw q D f Ef α e g hn)=
      weightSemanticFields negate sg k φ d raw (value φ d q) (bankPoly φ d D) (bankPoly φ d f) (bankPoly φ d Ef)
      (bankPoly φ d α) (bankPoly φ d e) (bankPoly φ d g) hf hn := by
  have h := weightUpperTape_read negate sg k φ d raw hd q D f Ef α e g hD hD9 hf hn
  dsimp only at h
  let o := weightUpperTape negate sg k d raw q D f Ef α e g hn
  change ActualUpperResult.mk (value φ d o.N) (value φ d o.H) (value φ d o.S) (value φ d o.Z) (value φ d o.E)=_
  unfold weightSemanticFields
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
theorem weightSemanticFields_congr (negate sg:Bool)(k:Nat) (φ : A→+*K) (d raw : Fin 364→A) (q : K)
    (D F Ef v e g F' Ef' v' e' g' : K[X]) (hf : F.Monic) (hn : F.natDegree=33)
    (hf' : F'.Monic) (hn' : F'.natDegree=33)
    (hF : F=F') (hEf : Ef=Ef') (hv : v=v') (he : e=e') (hg : g=g') :
    weightSemanticFields negate sg k φ d raw q D F Ef v e g hf hn=weightSemanticFields negate sg k φ d raw q D F' Ef' v' e' g' hf' hn' := by
  subst F' Ef' v' e' g'
  rfl
theorem weightSameBankUpper_semanticFields (negate sg:Bool)(k:Nat) (φ : A→+*K) (d raw : Fin 364→A) (q : A)
    (D Y E : K[X]) (hD : D.Monic) (hD9 : D.natDegree=9) :
    let g := upperG φ raw d q D Y
    let F := g^3-GammaActualUpperPE.Pe (intPhase negate:K)
    let ef := (E+cubeHigh Y (upperCorr φ raw d D Y) (C (φ q)))%ₘD
    let v := bankPoly φ d (alphaBank raw)-(bankPoly φ d (alphaBank raw))%ₘD+C (φ q)*bankPoly φ d (alphaTailBank raw)
    let e := (bankPoly φ d (alphaTailBank raw))%ₘD
    let hf := actual_f_monic_bank g (actual_g_monic_bank φ raw d q D Y hD hD9) (intPhase negate:K)
    weightedSameBankUpper (if sg then (-1:K) else 1) k φ d raw q (intPhase negate:K) D Y E hD hD9=weightSemanticFields negate sg k φ d raw (φ q) D F ef v e g hf.monic hf.natDegree_eq := by
  simp only [weightedSameBankUpper,weightSemanticFields]

noncomputable def weightPhysicalSameChartUpper (negate sg:Bool)(k:Nat) (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D : Fin 10→PT) (Y E : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9) : PhysicalUpper A :=
  let g := physicalG12 d raw q D Y
  let F := phaseFbank d negate g
  let w := physicalW9 d raw D Y
  let v := physicalV33 d raw q D
  let e := alphaTailBank raw
  let Ef := actualEfBank d D Y w E (pConst q)
  let hf := phaseF_monic φ d raw hd q negate D Y hD hD9
  weightUpperTape negate sg k d raw (pConst q) D F Ef v e g hf.natDegree_eq
theorem weightPhysicalSameChartUpper_reads (negate sg:Bool)(k:Nat) (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D : Fin 10→PT) (Y E : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9) :
    readPhysicalUpper φ d (weightPhysicalSameChartUpper negate sg k φ d raw hd q D Y E hD hD9)=
      weightedSameBankUpper (if sg then (-1:K) else 1) k φ d raw q (intPhase negate:K) (bankPoly φ d D) (bankPoly φ d Y) (bankPoly φ d E) hD hD9 := by
  let g := physicalG12 d raw q D Y
  let F := phaseFbank d negate g
  let w := physicalW9 d raw D Y
  let v := physicalV33 d raw q D
  let e := alphaTailBank raw
  let Ef := actualEfBank d D Y w E (pConst q)
  let hf := phaseF_monic φ d raw hd q negate D Y hD hD9
  let G := upperG φ raw d q (bankPoly φ d D) (bankPoly φ d Y)
  have hG : bankPoly φ d g=G := realG12_poly φ d raw hd q D Y hD hD9
  have hF : bankPoly φ d F=G^3-GammaActualUpperPE.Pe (intPhase negate:K) := by
    change bankPoly φ d (phaseFbank d negate g)=_
    rw [phaseF_poly φ d hd,hG]
  have hW := realW9_poly φ d raw hd q D Y hD hD9
  have hEf := actualEfBank_poly φ d hd D Y w E (pConst q) hD hD9
  simp only [value_const] at hEf
  rw [hW] at hEf
  have hv := realV33_poly φ d raw hd q D hD hD9
  have he := (realAlphaTail_read φ d raw D hD hD9).symm
  have h := weightReadPhysicalUpper_equal negate sg k φ d raw hd (pConst q) D F Ef v e g hD hD9 hf.monic hf.natDegree_eq
  simp only [value_const] at h
  change readPhysicalUpper φ d (weightUpperTape negate sg k d raw (pConst q) D F Ef v e g hf.natDegree_eq)=_
  exact h.trans ((weightSemanticFields_congr negate sg k φ d raw (φ q) (bankPoly φ d D) _ _ _ _ _ _ _ _ _ _
    hf.monic hf.natDegree_eq _ _ hF hEf hv he hG).trans
      (weightSameBankUpper_semanticFields negate sg k φ d raw q _ _ _ hD hD9).symm)

#print axioms weightPhysicalSameChartUpper_reads
end AtlasD6WeightedUpper