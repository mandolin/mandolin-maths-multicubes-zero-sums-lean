import D6GenericLabelProjection
import D6Tag1ProjectionClosure
set_option linter.all false
namespace AtlasD6GenericLabelProjErr
open Polynomial Matrix D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalProjectionZ D6LiteralAdjMV D6ActualMovingTwo D6Tag1ProjectionClosure AtlasD6GenericLabelProjection
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def label_EZ {nb nc:Nat} (d : Fin 364→A) (q : A) (D0 : Nat→PT) (b : Fin nb→PT) (c : Fin nc→PT)
    (E0 Z0 de inv : Fin 9→PT) (ei : PT) : Fin 9→PT :=
  let β := addT d (mt d poleP (cubeT d c)) (negT (cubeT d b))
  let u := mt d (mt d (cubeT d inv) β) E0
  let v := sc (sourceScalarCubeErr d (pConst 1) ei (pConst q)) poleP
  let e := addT d (addT d u v) (cubeErr9 d q Z0 de)
  initialRemainder d 9 D0 (List.ofFn e)
set_option maxHeartbeats 550000 in
theorem label_EZ_value {nb nc:Nat} (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D0 : Nat→PT) (D0' : K[X])
    (hm : D0'.Monic) (hn : D0'.natDegree=9) (hb : ∀ k,value φ d (D0 k)=D0'.coeff k)
    (b : Fin nb→PT) (c : Fin nc→PT) (E0 Z0 de inv : Fin 9→PT) (ei : PT) :
    pol φ d (label_EZ d q D0 b c E0 Z0 de inv ei)=
      ((pol φ d inv)^3*(GammaActualLowerTerminal.P*(pol φ d c)^3-(pol φ d b)^3)*pol φ d E0+
      GammaActualLowerTerminal.P*GammaActualLowerTerminal.cubeErr 1 (C (value φ d ei)) (C (φ q))+
      GammaActualLowerTerminal.cubeErr (pol φ d Z0) (pol φ d de) (C (φ q)))%ₘ D0' := by
  dsimp only [label_EZ,pol]
  rw [dv_tape φ d hd _ D0 D0' hm hn hb]
  change pol φ d (addT d (addT d (mt d (mt d (cubeT d inv)
      (addT d (mt d poleP (cubeT d c)) (negT (cubeT d b)))) E0)
      (sc (sourceScalarCubeErr d (pConst 1) ei (pConst q)) poleP))
        (cubeErr9 d q Z0 de))%ₘD0'=_
  simp only [pol_add φ d hd,pol_mul φ d hd,pol_neg,pol_sc,cubeT,pole_P_physical,
    physical_cubeErr φ d hd,sourceScalarCubeErr_value φ d hd,value_const,map_one,
    D6ActualMoving.cbErr,GammaActualLowerTerminal.cubeErr,map_add,map_mul,map_pow,C_ofNat]
  apply congrArg (fun x : K[X] => x %ₘ D0')
  unfold pol
  ring

theorem label_228_inverse_tape {nr:Nat} (φ : A→+*K) (d raw : Fin 364→A)
    (hd : ∀ i,φ (d i)≠0) (q : A)
    (bD : Nat→PT) (D R : K[X]) (hdm : D.Monic) (hdeg : D.natDegree=9)
    (hD : ∀ k,value φ d (bD k)=D.coeff k)
    (rt : Fin nr→PT)
    (hsize:9≤nr) (hR : polyOf (value φ d ∘ rt)=R)
    (h228 : d 228=raw 228*(actualSupportD d 8 bD (List.ofFn rt)).1.num+raw 229*q) :
    let S : Matrix (Fin 9) (Fin 9) K := fun k j=>((R*X^j.val)%ₘD).coeff k.val
    let out := actualSupportD d 8 bD (List.ofFn rt)
    let u := physInv d 228 out.1 (raw 228) (raw 229)
    value φ d u.1*S.det=1+φ q*value φ d u.2 ∧
    ∀k,value φ d (projectInvTape d raw bD (List.ofFn rt) k)=
      value φ d u.1*(S.adjugate *ᵥ (fun i=>if i.val=0 then 1 else 0)) k := by
  have hdeg' : D.degree=9 := by rw [degree_eq_natDegree hdm.ne_zero,hdeg]; norm_num
  have hre := D6PhysicalMovingInputs.monic_rejoin D 9 hdm hdeg
  have ht : pref (value φ d ∘ padded (List.ofFn rt)) (8+1+((List.ofFn rt).length-(8+1)))=R :=
    (D6ActualMovingTwo.pref_tape φ d rt _ (by simp; omega)).trans hR
  obtain ⟨hdet,hadj⟩:=actual_support_ports φ d hd 8 R D hdm hdeg' hre _ _ hD ht
  constructor
  · rw [←hdet]
    exact physical_session_inverse φ d hd 228 _ q _ _ h228
  · intro k
    simp only [projectInvTape,value_mul]
    rw [hadj k]

theorem label_228_rem (n:Nat)(hn0:9≤n) (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT) (a : Fin (n+1)→PT) (b : Fin (n-1)→PT) (c : Fin (n-3)→PT)
    (h228 : d 228=raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d raw q G)))
      (List.ofFn (label_R n d a b c))).1.num+raw 229*q) :
    let D0 := D0Tape d raw q G
    let bD := padded (List.ofFn D0)
    let rt := List.ofFn (label_R n d a b c)
    let inv := projectInvTape d raw bD rt
    let e := (physInv d 228 (actualSupportD d 8 bD rt).1 (raw 228) (raw 229)).2
    let D := pol φ d D0
    (pol φ d inv*((pol φ d b)^2-pol φ d a*pol φ d c))%ₘD=
     (1+C (φ q)*C (value φ d e))%ₘD := by
  dsimp only
  let D0 := D0Tape d raw q G
  let bD := padded (List.ofFn D0)
  let rt := label_R n d a b c
  let inv := projectInvTape d raw bD (List.ofFn rt)
  let u := physInv d 228 (actualSupportD d 8 bD (List.ofFn rt)).1 (raw 228) (raw 229)
  let D := pol φ d D0
  let R := (pol φ d b)^2-pol φ d a*pol φ d c
  obtain ⟨hm,hn,hb⟩:=D0Tape_spec φ d raw q G
  have hR : polyOf (value φ d ∘ rt)=R := label_R_value n hn0 φ d hd a b c
  have H := label_228_inverse_tape φ d raw hd q bD D R hm hn hb rt (by omega) hR h228
  change (polyOf (value φ d ∘ inv)*R)%ₘD=(1+C (φ q)*C (value φ d u.2))%ₘD
  exact inverse_rem9 D R hm hn (value φ d ∘ inv) (value φ d u.1) _ _ (funext H.2) H.1

#print axioms label_EZ_value
#print axioms label_228_inverse_tape
#print axioms label_228_rem
end AtlasD6GenericLabelProjErr