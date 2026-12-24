import D6SourceGeneralZ0
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral D6ActualMovingTwo D6PhysicalProjectionZ D6PhysicalProjectionCenters
variable {A K:Type*}[CommRing A][Nontrivial A][Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def ZGeneral (d raw:Fin 364→A)(q:A)(D:Nat→PT)(R:List PT)(r:Nat)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT)(k:Fin 9):PT×PT:=
 centerZ d raw q k (Z0General d raw D R r a b c k)
theorem ZGeneral_center (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(bD:Nat→PT)(D:K[X])(hm:D.Monic)(hn:D.natDegree=9)(hD:∀k,value φ d (bD k)=D.coeff k)
 (h230:d 230=raw 230+raw 231*q)(r:Nat)(hr:0<r)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT):
 let R:=List.ofFn (projectionRGeneral d r a b c)
 let z:=ZGeneral d raw q bD R r a b c
 let inv:=pol φ d (projectInvTape d raw bD R)
 pol φ d (fun k=>(z k).1)=((GammaActualLowerTerminal.P*(pol φ d c)^2-pol φ d a*pol φ d b)*inv)%ₘD+C (φ q)*pol φ d (fun k=>(z k).2):=by
 dsimp only
 have hv:=tap_center φ d q (fun k=>(ZGeneral d raw q bD (List.ofFn (projectionRGeneral d r a b c)) r a b c k).1)
   (Z0General d raw bD (List.ofFn (projectionRGeneral d r a b c)) r a b c)
   (fun k=>(ZGeneral d raw q bD (List.ofFn (projectionRGeneral d r a b c)) r a b c k).2)
   (fun k=>physical_session_center φ d hd 230 _ q _ _ _ h230)
 change pol φ d _=pol φ d _+C (φ q)*pol φ d _ at hv
 rw [hv,projection_Z0General_remainder φ d raw hd bD D hm hn hD r hr a b c]
def EZGeneral (d:Fin 364→A)(q:A)(D0:Nat→PT){lb lc:Nat}(b:Fin lb→PT)(c:Fin lc→PT)
 (E0 Z0 de inv:Fin 9→PT)(ei:PT):Fin 9→PT:=
 let β:=addT d (mt d poleP (cubeT d c)) (negT (cubeT d b))
 let u:=mt d (mt d (cubeT d inv) β) E0
 let v:=sc (sourceScalarCubeErr d (pConst 1) ei (pConst q)) poleP
 let e:=addT d (addT d u v) (cubeErr9 d q Z0 de)
 initialRemainder d 9 D0 (List.ofFn e)
theorem EZGeneral_value (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(D0:Nat→PT)(D0':K[X])
 (hm:D0'.Monic)(hn:D0'.natDegree=9)(hb:∀k,value φ d (D0 k)=D0'.coeff k)
 {lb lc:Nat}(b:Fin lb→PT)(c:Fin lc→PT)(E0 Z0 de inv:Fin 9→PT)(ei:PT):
 pol φ d (EZGeneral d q D0 b c E0 Z0 de inv ei)=
      ((pol φ d inv)^3*(GammaActualLowerTerminal.P*(pol φ d c)^3-(pol φ d b)^3)*pol φ d E0+
      GammaActualLowerTerminal.P*GammaActualLowerTerminal.cubeErr 1 (C (value φ d ei)) (C (φ q))+
      GammaActualLowerTerminal.cubeErr (pol φ d Z0) (pol φ d de) (C (φ q)))%ₘ D0' := by
  dsimp only [EZGeneral,pol]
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
#print axioms ZGeneral_center
#print axioms EZGeneral_value
end AtlasD6SourceCell
