import D6Tag1PhysicalUpperWholeAdapt
import D6Tag1SameInputBankAdapters
import D6Tag1SameUpperRead
set_option linter.all false
set_option maxHeartbeats 650000
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT GammaUpperProductionCore GammaActualUpperFinalChain GammaActualUpperCRT
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
noncomputable def readPhysicalUpper (φ : A→+*K) (d : Fin 364→A) (o : PhysicalUpper A) : ActualUpperResult K :=
  ⟨value φ d o.N,value φ d o.H,value φ d o.S,value φ d o.Z,value φ d o.E⟩
noncomputable def semanticFields (φ : A→+*K) (d raw : Fin 364→A) (q : K)
    (D F Ef v e g : K[X]) (hf : F.Monic) (hn : F.natDegree=33) : ActualUpperResult K :=
  let V := mk F v
  let p := fun i : Fin F.natDegree=>value φ d (phiBank raw (Fin.cast hn i))
  let x := mk F (1+C 18*X)
  let G := mk F g
  let H := obs F hf V p 1
  let S := obs F hf V p x
  let W := obs F hf V p G
  ⟨slotDet D F Ef v e,H,S,3*H*W,(108*H^3*powerdiff F hf V p G 2-powerdiff F hf V p x 5)*q^9⟩
theorem readPhysicalUpper_equal (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : PT) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (α : Fin 33→PT) (e : Fin 9→PT) (g : Fin 12→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (hf : (bankPoly φ d f).Monic) (hn : (bankPoly φ d f).natDegree=33) :
    readPhysicalUpper φ d (physicalUpperTape d raw q D f Ef α e g hn)=
      semanticFields φ d raw (value φ d q) (bankPoly φ d D) (bankPoly φ d f) (bankPoly φ d Ef)
      (bankPoly φ d α) (bankPoly φ d e) (bankPoly φ d g) hf hn := by
  have h := physicalUpperTape_read φ d raw hd q D f Ef α e g hD hD9 hf hn
  dsimp only at h
  let o := physicalUpperTape d raw q D f Ef α e g hn
  change ActualUpperResult.mk (value φ d o.N) (value φ d o.H) (value φ d o.S) (value φ d o.Z) (value φ d o.E)=_
  unfold semanticFields
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2]
theorem semanticFields_congr (φ : A→+*K) (d raw : Fin 364→A) (q : K)
    (D F Ef v e g F' Ef' v' e' g' : K[X]) (hf : F.Monic) (hn : F.natDegree=33)
    (hf' : F'.Monic) (hn' : F'.natDegree=33)
    (hF : F=F') (hEf : Ef=Ef') (hv : v=v') (he : e=e') (hg : g=g') :
    semanticFields φ d raw q D F Ef v e g hf hn=semanticFields φ d raw q D F' Ef' v' e' g' hf' hn' := by
  subst F' Ef' v' e' g'
  rfl
theorem sameBankUpper_semanticFields (φ : A→+*K) (d raw : Fin 364→A) (q : A)
    (D Y E : K[X]) (hD : D.Monic) (hD9 : D.natDegree=9) :
    let g := upperG φ raw d q D Y
    let F := g^3-GammaActualUpperPE.Pe 1
    let ef := (E+cubeHigh Y (upperCorr φ raw d D Y) (C (φ q)))%ₘD
    let v := bankPoly φ d (alphaBank raw)-(bankPoly φ d (alphaBank raw))%ₘD+C (φ q)*bankPoly φ d (alphaTailBank raw)
    let e := (bankPoly φ d (alphaTailBank raw))%ₘD
    let hf := actual_f_monic_bank g (actual_g_monic_bank φ raw d q D Y hD hD9) 1
    sameBankUpper φ d raw q 1 D Y E hD hD9=semanticFields φ d raw (φ q) D F ef v e g hf.monic hf.natDegree_eq := by
  simp only [sameBankUpper,semanticFields,pow_one,map_one]
#print axioms readPhysicalUpper_equal
#print axioms sameBankUpper_semanticFields
end D6Tag1ActualUpperPorts

