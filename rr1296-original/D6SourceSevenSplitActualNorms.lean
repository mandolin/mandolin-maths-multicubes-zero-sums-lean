import D6SourceSevenSplitPhysical
import D6SourceSevenSplitCoreAssemble
import D6SourceSevenNstripPhysical
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def splitActualD4 (c V:R):R:= -(-c^2*V)^3-V^3
def splitActualRow (c V X Y B ell r:R):Fin 8→R:=
 let d:=splitActualD4 c V
 splitRowPhysical c V (splitJ0 d ell) (splitG0 c V X Y) (splitR0 d ell V B) (splitT0 d ell V B) ell r
def splitActualFaceD (c V X Y B ell r:R):R:=rowFaces (splitActualRow c V X Y B ell r) 0
def splitActualFaceL (c V X Y B ell r:R):R:=
 let q:=splitActualRow c V X Y B ell r
 faceL (q 0) (q 1) (splitActualD4 c V) (rowM q) (q 4) (q 5)
def splitActualData (c V X Y B ell r:R):Fin 6→R:=
 let d:=splitActualD4 c V
 let DD:=splitActualFaceD c V X Y B ell r
 let LL:=splitActualFaceL c V X Y B ell r
 splitFaceData c V (splitJ0 d ell) (splitG0 c V X Y) (splitR0 d ell V B) (splitT0 d ell V B) ell r DD LL
theorem splitActual_d4 (c V X Y B ell r:R):rowD4 (splitActualRow c V X Y B ell r)=splitActualD4 c V:=rfl
theorem splitActual_L_relation (c V X Y B ell r:R):
 (c*V)*ell*splitActualFaceL c V X Y B ell r=splitActualFaceD c V X Y B ell r:=by
 exact splitRow_L_relation c V _ _ _ _ ell r (splitActualD4 c V) (splitJ0_R_T_relation _ ell V B)
theorem splitActualFacePlus (c V X Y B ell r:R):
 let d:=splitActualD4 c V
 let J:=splitJ0 d ell
 let C:=splitCoreC c V (splitG0 c V X Y) r (splitActualFaceD c V X Y B ell r)
 splitFacePlus V (c*V) (splitActualData c V X Y B ell r)=fun k=>C*(![J,0,J*ell]:Fin 3→R) k:=by
 dsimp only
 exact splitFacePlus_exact c V _ _ _ _ ell r _ _ (splitActual_L_relation c V X Y B ell r)
theorem splitActualFaceMinus (c V X Y B ell r:R):
 let d:=splitActualD4 c V
 let C:=splitCoreC c V (splitG0 c V X Y) r (splitActualFaceD c V X Y B ell r)
 splitFaceMinus V (c*V) (splitActualData c V X Y B ell r)=fun k=>C*(![-splitT0 d ell V B,splitR0 d ell V B,ell*splitT0 d ell V B]:Fin 3→R) k:=by
 dsimp only
 exact splitFaceMinus_exact c V _ _ _ _ ell r _ _ (splitActual_L_relation c V X Y B ell r)
def splitActualNR (c V X Y B ell r:R):R:=
 let f:=splitActualData c V X Y B ell r
 seedR (-c^2*V) V (splitActualD4 c V) (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
def splitActualNI (c V X Y B ell r:R):R:=
 let f:=splitActualData c V X Y B ell r
 seedI (-c^2*V) V (splitActualD4 c V) (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
def splitActualNJ (c V X Y B ell r:R):R:=
 let f:=splitActualData c V X Y B ell r
 seedJ (-c^2*V) V (splitActualD4 c V) (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
theorem splitActual_normplus (c V X Y B ell r:R):
 let d:=splitActualD4 c V
 let J:=splitJ0 d ell
 let C:=splitCoreC c V (splitG0 c V X Y) r (splitActualFaceD c V X Y B ell r)
 3*(V^2*splitActualNR c V X Y B ell r+V*(c*V)*splitActualNI c V X Y B ell r)=C^3*J^4:=by
 dsimp only
 let d:=splitActualD4 c V
 let J:=splitJ0 d ell
 let C:=splitCoreC c V (splitG0 c V X Y) r (splitActualFaceD c V X Y B ell r)
 let f:=splitActualData c V X Y B ell r
 have hp:=splitN_plus c V d (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
 change N d (splitFacePlus V (c*V) f 0) (splitFacePlus V (c*V) f 1) (splitFacePlus V (c*V) f 2)=V^2*splitActualNR c V X Y B ell r+V*(c*V)*splitActualNI c V X Y B ell r at hp
 have he:splitFacePlus V (c*V) f=fun k=>C*(![J,0,J*ell]:Fin 3→R) k:=splitActualFacePlus c V X Y B ell r
 rw [he] at hp
 have hN:N d (C*J) (C*0) (C*(J*ell))=C^3*N d J 0 (J*ell):=splitN_scale d J 0 (J*ell) C
 change N d (C*J) (C*0) (C*(J*ell))=_ at hp
 rw [hN] at hp
 have ha:3*N d J 0 (J*ell)=J^4:=splitN_plus_anchor d ell J rfl
 change 3*(V^2*splitActualNR c V X Y B ell r+V*(c*V)*splitActualNI c V X Y B ell r)=C^3*J^4
 linear_combination -3*hp+C^3*ha
theorem splitActual_normminus (c V X Y B ell r:R):
 let d:=splitActualD4 c V
 let J:=splitJ0 d ell
 let C:=splitCoreC c V (splitG0 c V X Y) r (splitActualFaceD c V X Y B ell r)
 9*(V^2*splitActualNR c V X Y B ell r-V*(c*V)*splitActualNI c V X Y B ell r)=C^3*(16*V)^3*(d-4*B^3)*J^2:=by
 dsimp only
 let d:=splitActualD4 c V
 let J:=splitJ0 d ell
 let C:=splitCoreC c V (splitG0 c V X Y) r (splitActualFaceD c V X Y B ell r)
 let f:=splitActualData c V X Y B ell r
 let T0:=splitT0 d ell V B
 let R0:=splitR0 d ell V B
 have hp:=splitN_minus c V d (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
 change N d (splitFaceMinus V (c*V) f 0) (splitFaceMinus V (c*V) f 1) (splitFaceMinus V (c*V) f 2)=V^2*splitActualNR c V X Y B ell r-V*(c*V)*splitActualNI c V X Y B ell r at hp
 have he:splitFaceMinus V (c*V) f=fun k=>C*(![-T0,R0,ell*T0]:Fin 3→R) k:=splitActualFaceMinus c V X Y B ell r
 rw [he] at hp
 change N d (C*(-T0)) (C*R0) (C*(ell*T0))=_ at hp
 rw [splitN_scale] at hp
 have hN:N d (-T0) R0 (ell*T0)=(16*V)^3*(d-4*B^3)*(16+d*d*ell^3)^2:=splitN_minus_anchor d ell V B
 rw [hN] at hp
 change 9*(V^2*splitActualNR c V X Y B ell r-V*(c*V)*splitActualNI c V X Y B ell r)=C^3*(16*V)^3*(d-4*B^3)*J^2
 unfold J splitJ0
 linear_combination -9*hp
theorem splitActual_Jseed (c V X Y B ell r:R):
 let d:=splitActualD4 c V
 let J:=splitJ0 d ell
 let C:=splitCoreC c V (splitG0 c V X Y) r (splitActualFaceD c V X Y B ell r)
 3*V*splitActualNJ c V X Y B ell r= -16*V*B*C^2*J^2:=by
 dsimp only
 let d:=splitActualD4 c V
 let J:=splitJ0 d ell
 let C:=splitCoreC c V (splitG0 c V X Y) r (splitActualFaceD c V X Y B ell r)
 let f:=splitActualData c V X Y B ell r
 let T0:=splitT0 d ell V B
 let R0:=splitR0 d ell V B
 have hp:=splitJ_pm c V d (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
 change V*splitActualNJ c V X Y B ell r=4*splitFacePlus V (c*V) f 0*splitFaceMinus V (c*V) f 0+d*(splitFacePlus V (c*V) f 1*splitFaceMinus V (c*V) f 2+splitFaceMinus V (c*V) f 1*splitFacePlus V (c*V) f 2) at hp
 have he:splitFacePlus V (c*V) f=fun k=>C*(![J,0,J*ell]:Fin 3→R) k:=splitActualFacePlus c V X Y B ell r
 have hm:splitFaceMinus V (c*V) f=fun k=>C*(![-T0,R0,ell*T0]:Fin 3→R) k:=splitActualFaceMinus c V X Y B ell r
 rw [he,hm] at hp
 change V*splitActualNJ c V X Y B ell r=4*(C*J)*(C*(-T0))+d*((C*0)*(C*(ell*T0))+(C*R0)*(C*(J*ell))) at hp
 have ha:3*(-4*T0+d*R0*ell)= -16*V*B*J:=by dsimp [T0,R0,J,splitJ0,splitT0,splitR0];ring
 change 3*V*splitActualNJ c V X Y B ell r= -16*V*B*C^2*J^2
 linear_combination 3*hp+C^2*J*ha
#print axioms splitActualFacePlus
#print axioms splitActualFaceMinus
#print axioms splitActual_normplus
#print axioms splitActual_normminus
#print axioms splitActual_Jseed
end AtlasD6SevenActual
