import D6SourceSevenActualPhysicalCore
import D6SourceSevenBVDLocalOrders
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial AtlasD6SevenInterface
noncomputable local instance sgBVDCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
noncomputable def sgBAlter:SevenGammaR:=BslotAlter (sgTail 49) sgE17B.2.1 (sgTail 50) sgE17B.2.2.2.2
noncomputable def sgVAlter:SevenGammaR:=VslotAlter (sgTail 70) sgE17D.2.1 (sgTail 73) sgE17D.2.2.2.2
theorem sgB_actual_order28 (lam:SevenGammaR)(sh:Fin 8→SevenGammaR[X])(sk sl:SevenGammaR[X])(A L1:Fin 5→SevenGammaR[X])(j:Fin 5):
 let row:=splitPolyRow lam sgRowB sh
 let fs:=correctedFace lam sgE17B.1 sgBAlter 4 row
 X^28∣secTriple A L1 (sourceL2 lam (sgTail 56) 0 sk sl) (rowSeedWithFaces row fs) j:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 letI : CharZero SevenGammaR:=SevenGammaCharZero
 exact Bslot_local_order28 lam (sgTail 49) sgE17B.2.1 sgE17B.2.2.1 sgE17B.2.2.2.1 (sgTail 50) (sgTail 51) (sgTail 52) (sgTail 53) sgE17B.1 sgE17B.2.2.2.2 (sgTail 56) sh sk sl A L1 sgE17B_rel j
theorem sgV_actual_order24 (lam:SevenGammaR)(sh:Fin 8→SevenGammaR[X])(A L1 L2:Fin 5→SevenGammaR[X])(j:Fin 5):
 let row:=splitPolyRow lam sgRowV sh
 let fs:=correctedFace lam sgE17D.1 sgVAlter 1 row
 X^24∣secTriple A L1 L2 (rowSeedWithFaces row fs) j:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 letI : CharZero SevenGammaR:=SevenGammaCharZero
 exact Vslot_local_order24 lam (sgTail 70) sgE17D.2.1 sgE17D.2.2.1 sgE17D.2.2.2.1 (sgTail 73) (sgTail 71) (sgTail 72) (sgTail 74) sgE17D.1 sgE17D.2.2.2.2 sh A L1 L2 sgE17D_rel j
theorem sgD_actual_order24 (lam:SevenGammaR)(sh:Fin 8→SevenGammaR[X])(A L1 L2:Fin 5→SevenGammaR[X])(j:Fin 5):
 X^24∣secTriple A L1 L2 (faceSeedRow (splitPolyRow lam sgRowD sh)) j:=by
 letI : IsDomain SevenGammaR:=integerInterface_domain _
 letI : CharZero SevenGammaR:=SevenGammaCharZero
 exact Dslot_local_order24 lam (sgF8 0+sgF8 2) (sgF8 1+sgF8 3) (sgF8 0-sgF8 2) (sgF8 1-sgF8 3) (sgF8 4) (sgTail 79) (sgTail 80) sh A L1 L2 sgF8_shape j
#print axioms sgB_actual_order28
#print axioms sgV_actual_order24
#print axioms sgD_actual_order24
end AtlasD6SevenActual
