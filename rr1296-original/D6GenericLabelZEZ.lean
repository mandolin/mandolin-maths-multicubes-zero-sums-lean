import D6GenericLabelProjErr
set_option linter.all false
namespace AtlasD6GenericLabelZEZ
open Polynomial Matrix D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalProjectionZ D6LiteralAdjMV D6ActualMovingTwo D6Tag1ProjectionClosure AtlasD6GenericLabelProjection AtlasD6GenericLabelProjErr GammaActualActiveFloor
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def label_ZTape (n:Nat) (d raw : Fin 364→A) (q : A) (D : Nat→PT) (R : List PT)
    (a : Fin (n+1)→PT) (b : Fin (n-1)→PT) (c : Fin (n-3)→PT) (k : Fin 9) : PT × PT :=
  centerZ d raw q k (label_Z0 n d raw D R a b c k)
theorem label_Z_230_from_228 (n:Nat)(hn0:9≤n) (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (bD : Nat→PT) (D : K[X]) (hdm : D.Monic) (hdeg : D.natDegree=9)
    (hD : ∀ k,value φ d (bD k)=D.coeff k)
    (h230 : d 230=raw 230+raw 231*q)
    (a : Fin (n+1)→PT) (b : Fin (n-1)→PT) (c : Fin (n-3)→PT) :
    let R := List.ofFn (label_R n d a b c)
    let z := label_ZTape n d raw q bD R a b c
    let inv := tap φ d (projectInvTape d raw bD R)
    tap φ d (fun k=>(z k).1)=
      ((GammaActualLowerTerminal.P*(polyOf (value φ d ∘ c))^2-
        polyOf (value φ d ∘ a)*polyOf (value φ d ∘ b))*inv)%ₘD+
         C (φ q)*tap φ d (fun k=>(z k).2) := by
  dsimp only
  have hv := tap_center φ d q (fun k=>(label_ZTape n d raw q bD (List.ofFn (label_R n d a b c)) a b c k).1)
    (label_Z0 n d raw bD (List.ofFn (label_R n d a b c)) a b c)
    (fun k=>(label_ZTape n d raw q bD (List.ofFn (label_R n d a b c)) a b c k).2)
    (fun k=>physical_session_center φ d hd 230 _ q _ _ _ h230)
  rw [hv,label_Z0_value n hn0 φ d raw hd bD D hdm hdeg hD a b c] <;> rfl

noncomputable def label_lateZ (n:Nat) (d raw : Fin 364→A) (q : A) (G : Fin 10→PT)
    (a : Fin (n+1)→PT) (b : Fin (n-1)→PT) (c : Fin (n-3)→PT) (k : Fin 9) : PT :=
  let D := padded (List.ofFn (D0Tape d raw q G))
  let R := List.ofFn (label_R n d a b c)
  (label_ZTape n d raw q D R a b c k).1

noncomputable def label_stageEZ (n:Nat) (d raw : Fin 364→A) (q : A) (G : Fin 10→PT)
    (a : Fin (n+1)→PT) (b : Fin (n-1)→PT) (c : Fin (n-3)→PT)
    {l m : Nat} (H : Fin l→PT) (err : Fin m→PT) : Fin 9→PT :=
  let bD := padded (List.ofFn (D0Tape d raw q G))
  let rt := List.ofFn (label_R n d a b c)
  let inv := projectInvTape d raw bD rt
  let ei := (physInv d 228 (actualSupportD d 8 bD rt).1 (raw 228) (raw 229)).2
  let Z0 := label_Z0 n d raw bD rt a b c
  let de := fun k=>(centerZ d raw q k (Z0 k)).2
  let E0 := E0Tape d bD H G (zeta217Tape d raw q G) err (tau215 d raw G) (G 9)
  label_EZ d q bD b c E0 Z0 de inv ei
set_option maxHeartbeats 520000 in
theorem label_Z_EZ_identity (n:Nat)(hn0:9≤n) (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT) (a : Fin (n+1)→PT) (b : Fin (n-1)→PT) (c : Fin (n-3)→PT)
    (h215 : d 215=raw 215*(lead215 G).num+raw 216*q)
    (h217 : d 217=raw 217+raw 218*q)
    (h228 : d 228=raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d raw q G)))
      (List.ofFn (label_R n d a b c))).1.num+raw 229*q)
    (h230 : d 230=raw 230+raw 231*q)
    {l m : Nat} (H : Fin l→PT) (err : Fin m→PT)
    (hN : norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)=
      pol φ d H*pol φ d G+C (φ q)*pol φ d err) :
    ((pol φ d (label_lateZ n d raw q G a b c))^3-GammaActualLowerTerminal.P)%ₘ(pol φ d (D0Tape d raw q G))=
       C (φ q)*pol φ d (label_stageEZ n d raw q G a b c H err) := by
  let D := pol φ d (D0Tape d raw q G)
  let bD := padded (List.ofFn (D0Tape d raw q G))
  let rt := List.ofFn (label_R n d a b c)
  let inv := projectInvTape d raw bD rt
  let ei := (physInv d 228 (actualSupportD d 8 bD rt).1 (raw 228) (raw 229)).2
  let Z0 := label_Z0 n d raw bD rt a b c
  let de := fun k=>(centerZ d raw q k (Z0 k)).2
  let E0 := E0Tape d bD H G (zeta217Tape d raw q G) err (tau215 d raw G) (G 9)
  obtain ⟨hm,hn,hb⟩:=D0Tape_spec φ d raw q G
  have hI := label_228_rem n hn0 φ d raw hd q G a b c h228
  have hN0 := actual_N_to_E0 φ d raw hd q G h215 h217 H err _ hN
  have hZ := label_Z_230_from_228 n hn0 φ d raw hd q bD D hm hn hb h230 a b c
  have hZ0 := label_Z0_value n hn0 φ d raw hd bD D hm hn hb a b c
  change pol φ d (label_lateZ n d raw q G a b c)=
     ((GammaActualLowerTerminal.P*(pol φ d c)^2-pol φ d a*pol φ d b)*pol φ d inv)%ₘD+
        C (φ q)*pol φ d de at hZ
  change pol φ d Z0=((GammaActualLowerTerminal.P*(pol φ d c)^2-pol φ d a*pol φ d b)*pol φ d inv)%ₘD at hZ0
  have hE := label_EZ_value φ d hd q bD D hm hn hb b c E0 Z0 de inv ei
  change ((pol φ d (label_lateZ n d raw q G a b c))^3-GammaActualLowerTerminal.P)%ₘD=
       C (φ q)*pol φ d (label_EZ d q bD b c E0 Z0 de inv ei)
  rw [hZ,hE,hZ0]
  rw [mul_comm (GammaActualLowerTerminal.P*(pol φ d c)^2-pol φ d a*pol φ d b) (pol φ d inv)]
  exact actual_project_Z D _ (pol φ d a) (pol φ d b) (pol φ d c) (pol φ d E0)
     (pol φ d inv) (C (value φ d ei)) (pol φ d de) hm (φ q) hN0 hI

#print axioms label_Z_230_from_228
#print axioms label_Z_EZ_identity
end AtlasD6GenericLabelZEZ