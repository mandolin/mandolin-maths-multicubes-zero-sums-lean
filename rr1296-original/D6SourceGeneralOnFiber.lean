import D6SourceGeneralResidual
import D6Tag1ActualFibre
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral D6ActualMovingTwo GammaActualActiveFloor D6Tag1PhysicalOrchestration
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
def onErrGeneral (d : Fin 364→A) {n la lb lc:Nat} (a : Fin la→PT) (b : Fin lb→PT) (c : Fin lc→PT) (z : Fin n→PT) :=
  addT d (addT d (cubeT d b) (mt d (addT d (cubeT d z) poleP) (cubeT d c)))
    (negT (sc (pConst 3) (mt d (mt d a b) c)))
def onFiberGeneral (d : Fin 364→A) {n la lb lc:Nat} (a : Fin la→PT) (b : Fin lb→PT) (c : Fin lc→PT)
    (u z v : Fin n→PT) (D : Fin (n+1)→PT) : Fin n→PT :=
  let y:=mt d b z
  let t:=mt d c (mt d z z)
  let f:=addT d (mt d u (onAdj d a y t)) (negT (mt d v (onErrGeneral d a b c z)))
  initialRemainder d n (padded (List.ofFn D)) (List.ofFn f)
lemma onFiberGeneral_tag1 (d:Fin 364→A){n:Nat}(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT)(u z v:Fin n→PT)(D:Fin (n+1)→PT):
 onFiberGeneral d a b c u z v D=onFiberTape d a b c u z v D:=rfl
theorem onFiberGeneral_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    {n la lb lc:Nat} (a : Fin la→PT) (b : Fin lb→PT) (c : Fin lc→PT) (u z v : Fin n→PT)
    (D : Fin (n+1)→PT) (hm : (pol φ d D).Monic) (hn : (pol φ d D).natDegree=n) :
    let A := pol φ d a
    let B := pol φ d b
    let Cc := pol φ d c
    let zz := pol φ d z
    let P := GammaActualLowerTerminal.P
    pol φ d (onFiberGeneral d a b c u z v D)=
      (pol φ d u*((A+B*zz+Cc*zz^2)^2-3*(A*B*zz+A*Cc*zz^2+B*Cc*zz^3))-
        pol φ d v*(B^3+(zz^3+P)*Cc^3-3*A*B*Cc))%ₘ(pol φ d D) := by
  dsimp only [onFiberGeneral,pol]
  rw [dv_tape φ d hd _ _ _ hm hn (D6PhysicalMovingInputs.value_padded_polyOf φ d D)]
  change pol φ d (addT d (mt d u (onAdj d a (mt d b z) (mt d c (mt d z z)))) (negT (mt d v (onErrGeneral d a b c z))))%ₘ(pol φ d D)=_
  simp only [onAdj,onErrGeneral,cubeT,pol_add φ d hd,pol_mul φ d hd,pol_neg,pol_sc,pole_P_physical,
    value_const,map_ofNat,C_ofNat]
  apply congrArg (fun x : K[X] => x %ₘ (pol φ d D))
  unfold pol
  ring
theorem onFiberGeneral_residual (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) {n la lb lc:Nat} (a : Fin la→PT) (b : Fin lb→PT) (c : Fin lc→PT) (u z v : Fin n→PT)
    (D : Fin (n+1)→PT) (hm : (pol φ d D).Monic) (hn : (pol φ d D).natDegree=n)
    (hz : ((pol φ d z)^3-GammaActualLowerTerminal.P)%ₘ(pol φ d D)=C (φ q)*pol φ d v)
    (hu : (pol φ d a+pol φ d b*pol φ d z+pol φ d c*(pol φ d z)^2)%ₘ(pol φ d D)=C (φ q)*pol φ d u) :
    norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)%ₘ(pol φ d D)=
     C (φ q)*pol φ d (onFiberGeneral d a b c u z v D) := by
  rw [onFiberGeneral_value φ d hd a b c u z v D hm hn]
  exact actual_onfiber_N _ _ _ _ _ _ _ _ hm _ hz hu
#print axioms onFiberGeneral_residual
end AtlasD6SourceCell
