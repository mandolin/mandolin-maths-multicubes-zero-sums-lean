import D6GenericLabelPacks
set_option linter.all false
namespace AtlasD6GenericLabelFibre
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral D6LiteralAdjMV D6ActualMovingTwo D6Tag1PhysicalOrchestration GammaActualActiveFloor
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def label_onErr (d : Fin 364→A) {n na nb nc : Nat} (a : Fin na→PT) (b : Fin nb→PT) (c : Fin nc→PT) (z : Fin n→PT) :=
  addT d (addT d (cubeT d b) (mt d (addT d (cubeT d z) poleP) (cubeT d c)))
    (negT (sc (pConst 3) (mt d (mt d a b) c)))
def label_onFiberTape (d : Fin 364→A) {n na nb nc : Nat} (a : Fin na→PT) (b : Fin nb→PT) (c : Fin nc→PT)
    (u z v : Fin n→PT) (D : Fin (n+1)→PT) : Fin n→PT :=
  let y:=mt d b z
  let t:=mt d c (mt d z z)
  let f:=addT d (mt d u (onAdj d a y t)) (negT (mt d v (label_onErr d a b c z)))
  initialRemainder d n (padded (List.ofFn D)) (List.ofFn f)
set_option maxHeartbeats 660000 in
theorem label_onFiberTape_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    {n na nb nc : Nat} (a : Fin na→PT) (b : Fin nb→PT) (c : Fin nc→PT) (u z v : Fin n→PT)
    (D : Fin (n+1)→PT) (hm : (pol φ d D).Monic) (hn : (pol φ d D).natDegree=n) :
    let A := pol φ d a
    let B := pol φ d b
    let Cc := pol φ d c
    let zz := pol φ d z
    let P := GammaActualLowerTerminal.P
    pol φ d (label_onFiberTape d a b c u z v D)=
      (pol φ d u*((A+B*zz+Cc*zz^2)^2-3*(A*B*zz+A*Cc*zz^2+B*Cc*zz^3))-
        pol φ d v*(B^3+(zz^3+P)*Cc^3-3*A*B*Cc))%ₘ(pol φ d D) := by
  dsimp only [label_onFiberTape,pol]
  rw [dv_tape φ d hd _ _ _ hm hn (D6PhysicalMovingInputs.value_padded_polyOf φ d D)]
  change pol φ d (addT d (mt d u (onAdj d a (mt d b z) (mt d c (mt d z z)))) (negT (mt d v (label_onErr d a b c z))))%ₘ(pol φ d D)=_
  simp only [onAdj,label_onErr,cubeT,pol_add φ d hd,pol_mul φ d hd,pol_neg,pol_sc,pole_P_physical,
    value_const,map_ofNat,C_ofNat]
  apply congrArg (fun x : K[X] => x %ₘ (pol φ d D))
  unfold pol
  ring
theorem label_onFiberTape_residual (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) {n na nb nc : Nat} (a : Fin na→PT) (b : Fin nb→PT) (c : Fin nc→PT) (u z v : Fin n→PT)
    (D : Fin (n+1)→PT) (hm : (pol φ d D).Monic) (hn : (pol φ d D).natDegree=n)
    (hz : ((pol φ d z)^3-GammaActualLowerTerminal.P)%ₘ(pol φ d D)=C (φ q)*pol φ d v)
    (hu : (pol φ d a+pol φ d b*pol φ d z+pol φ d c*(pol φ d z)^2)%ₘ(pol φ d D)=C (φ q)*pol φ d u) :
    norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)%ₘ(pol φ d D)=
     C (φ q)*pol φ d (label_onFiberTape d a b c u z v D) := by
  rw [label_onFiberTape_value φ d hd a b c u z v D hm hn]
  exact actual_onfiber_N _ _ _ _ _ _ _ _ hm _ hz hu
noncomputable def label_materializeFibre (d raw : Fin 364→A) (j : Fin 4) {n l na nb nc : Nat}
    (a : Fin na→PT) (b : Fin nb→PT) (c : Fin nc→PT) (H : Fin l→PT)
    (f : RawFibre A n) : Fibre A (n+1) :=
  ⟨f.D,label_onFiberTape d a b c f.u f.z f.v f.D,supportInv d raw j f.D H,supportE d raw j f.D H⟩
theorem label_fibre_legal (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (j : Fin 4) {n h l m na nb nc : Nat} (st : Stage A h l m)
    (a : Fin na→PT) (b : Fin nb→PT) (c : Fin nc→PT) (f : RawFibre A n)
    (hm : (pol φ d f.D).Monic) (hn : (pol φ d f.D).natDegree=n+1)
    (hz : ((pol φ d f.z)^3-GammaActualLowerTerminal.P)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.v)
    (hu : (pol φ d a+pol φ d b*pol φ d f.z+pol φ d c*(pol φ d f.z)^2)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.u)
    (hr : d (supportRead j)=raw (supportRead j)*
      (actualSupportD d n (padded (List.ofFn f.D)) (List.ofFn st.H)).1.num+raw (supportReadNext j)*q) :
    legalStep φ d q (norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c))
      st (label_materializeFibre d raw j a b c st.H f) :=
  ⟨hm,hn,label_onFiberTape_residual φ d hd q a b c f.u f.z f.v f.D hm hn hz hu,
    supportInv_rem φ d raw hd q j f.D st.H hm hn hr⟩

#print axioms label_fibre_legal
end AtlasD6GenericLabelFibre