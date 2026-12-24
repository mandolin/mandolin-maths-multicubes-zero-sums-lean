import D6SourceGeneralEZ
import D6Tag1ProjectionClosure
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial Matrix D6LiteralTapes D6FormalActualPorts D6LiteralAdjMV D6PhysicalProjectionZ
open D6PhysicalActualELiteral D6PhysicalProjectionCenters GammaActualActiveFloor D6Tag1ProjectionClosure
variable {A K:Type*}[CommRing A][Nontrivial A][Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def lateZGeneral (d raw:Fin 364→A)(q:A)(G:Fin 10→PT)(r:Nat)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT)(k:Fin 9):PT:=
 let D:=padded (List.ofFn (D0Tape d raw q G))
 let R:=List.ofFn (projectionRGeneral d r a b c)
 (ZGeneral d raw q D R r a b c k).1
theorem actual_228_remGeneral (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT) (r:Nat)(hr:0<r)(hlen:9≤2*r+3) (a : Fin (r+4)→PT) (b : Fin (r+2)→PT) (c : Fin r→PT)
    (h228 : d 228=raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d raw q G)))
      (List.ofFn (projectionRGeneral d r a b c))).1.num+raw 229*q) :
    let D0 := D0Tape d raw q G
    let bD := padded (List.ofFn D0)
    let rt := List.ofFn (projectionRGeneral d r a b c)
    let inv := projectInvTape d raw bD rt
    let e := (physInv d 228 (actualSupportD d 8 bD rt).1 (raw 228) (raw 229)).2
    let D := pol φ d D0
    (pol φ d inv*((pol φ d b)^2-pol φ d a*pol φ d c))%ₘD=
     (1+C (φ q)*C (value φ d e))%ₘD := by
  dsimp only
  let D0 := D0Tape d raw q G
  let bD := padded (List.ofFn D0)
  let rt := projectionRGeneral d r a b c
  let inv := projectInvTape d raw bD (List.ofFn rt)
  let u := physInv d 228 (actualSupportD d 8 bD (List.ofFn rt)).1 (raw 228) (raw 229)
  let D := pol φ d D0
  let R := (pol φ d b)^2-pol φ d a*pol φ d c
  obtain ⟨hm,hn,hb⟩:=D0Tape_spec φ d raw q G
  have hR : polyOf (value φ d ∘ rt)=R := projectionRGeneral_value φ d hd r a b c
  have H := actual_228_inverse_general φ d raw hd q bD D R hm hn hb rt hlen hR h228
  change (polyOf (value φ d ∘ inv)*R)%ₘD=(1+C (φ q)*C (value φ d u.2))%ₘD
  exact inverse_rem9 D R hm hn (value φ d ∘ inv) (value φ d u.1) _ _ (funext H.2) H.1
noncomputable def stageEZGeneral (d raw : Fin 364→A) (q : A) (G : Fin 10→PT)
    (r:Nat) (a : Fin (r+4)→PT) (b : Fin (r+2)→PT) (c : Fin r→PT)
    {l m : Nat} (H : Fin l→PT) (err : Fin m→PT) : Fin 9→PT :=
  let bD := padded (List.ofFn (D0Tape d raw q G))
  let rt := List.ofFn (projectionRGeneral d r a b c)
  let inv := projectInvTape d raw bD rt
  let ei := (physInv d 228 (actualSupportD d 8 bD rt).1 (raw 228) (raw 229)).2
  let Z0 := Z0General d raw bD rt r a b c
  let de := fun k=>(centerZ d raw q k (Z0 k)).2
  let E0 := E0Tape d bD H G (zeta217Tape d raw q G) err (tau215 d raw G) (G 9)
  EZGeneral d q bD b c E0 Z0 de inv ei
set_option maxHeartbeats 520000 in
theorem actual_Z_EZGeneral_identity (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT) (r:Nat)(hr:0<r)(hlen:9≤2*r+3) (a : Fin (r+4)→PT) (b : Fin (r+2)→PT) (c : Fin r→PT)
    (h215 : d 215=raw 215*(lead215 G).num+raw 216*q)
    (h217 : d 217=raw 217+raw 218*q)
    (h228 : d 228=raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d raw q G)))
      (List.ofFn (projectionRGeneral d r a b c))).1.num+raw 229*q)
    (h230 : d 230=raw 230+raw 231*q)
    {l m : Nat} (H : Fin l→PT) (err : Fin m→PT)
    (hN : norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)=
      pol φ d H*pol φ d G+C (φ q)*pol φ d err) :
    ((pol φ d (lateZGeneral d raw q G r a b c))^3-GammaActualLowerTerminal.P)%ₘ(pol φ d (D0Tape d raw q G))=
       C (φ q)*pol φ d (stageEZGeneral d raw q G r a b c H err) := by
  let D := pol φ d (D0Tape d raw q G)
  let bD := padded (List.ofFn (D0Tape d raw q G))
  let rt := List.ofFn (projectionRGeneral d r a b c)
  let inv := projectInvTape d raw bD rt
  let ei := (physInv d 228 (actualSupportD d 8 bD rt).1 (raw 228) (raw 229)).2
  let Z0 := Z0General d raw bD rt r a b c
  let de := fun k=>(centerZ d raw q k (Z0 k)).2
  let E0 := E0Tape d bD H G (zeta217Tape d raw q G) err (tau215 d raw G) (G 9)
  obtain ⟨hm,hn,hb⟩:=D0Tape_spec φ d raw q G
  have hI := actual_228_remGeneral φ d raw hd q G r hr hlen a b c h228
  have hN0 := actual_N_to_E0 φ d raw hd q G h215 h217 H err _ hN
  have hZ := ZGeneral_center φ d raw hd q bD D hm hn hb h230 r hr a b c
  have hZ0 := projection_Z0General_remainder φ d raw hd bD D hm hn hb r hr a b c
  change pol φ d (lateZGeneral d raw q G r a b c)=
     ((GammaActualLowerTerminal.P*(pol φ d c)^2-pol φ d a*pol φ d b)*pol φ d inv)%ₘD+
        C (φ q)*pol φ d de at hZ
  change pol φ d Z0=((GammaActualLowerTerminal.P*(pol φ d c)^2-pol φ d a*pol φ d b)*pol φ d inv)%ₘD at hZ0
  have hE := EZGeneral_value φ d hd q bD D hm hn hb b c E0 Z0 de inv ei
  change ((pol φ d (lateZGeneral d raw q G r a b c))^3-GammaActualLowerTerminal.P)%ₘD=
       C (φ q)*pol φ d (EZGeneral d q bD b c E0 Z0 de inv ei)
  rw [hZ,hE,hZ0]
  rw [mul_comm (GammaActualLowerTerminal.P*(pol φ d c)^2-pol φ d a*pol φ d b) (pol φ d inv)]
  exact actual_project_Z D _ (pol φ d a) (pol φ d b) (pol φ d c) (pol φ d E0)
     (pol φ d inv) (C (value φ d ei)) (pol φ d de) hm (φ q) hN0 hI
#print axioms actual_228_remGeneral
#print axioms actual_Z_EZGeneral_identity
end AtlasD6SourceCell
