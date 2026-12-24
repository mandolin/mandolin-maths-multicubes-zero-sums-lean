import D6SourceSevenSplitNorm
import D6SourceSevenUnit2Stability
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def splitT0 (d ell V B:R):R:=16*V*(4*B+d*ell)
def splitR0 (d ell V B:R):R:=16*V*(4-B*d*ell^2)
def splitJ0 (d ell:R):R:=3*(16+d*d*ell^3)
def splitG0 (c V X Y:R):R:=64*V*(V*Y+c*V*X)
def splitRowPhysical (c V J G R0 T0 ell r:R):Fin 8→R:=
 let j:=c*V
 ![-c^2*V,V,j*G*R0*r,-V*G*R0*r,j*G*(J*ell+ell*T0)*r,V*G*(J*ell-ell*T0)*r,
  -V*j*(J*J+G*G)*r,-V*(J*J-G*G)*r]
theorem splitRow_m (c V J G R0 T0 ell r:R):rowM (splitRowPhysical c V J G R0 T0 ell r)=4*V^2*(c*V)^2*J^2*G^2*r^2:=by
 simp [rowM,splitRowPhysical]
 ring
theorem splitRow_D (c V J G R0 T0 ell r:R):
 let q:=splitRowPhysical c V J G R0 T0 ell r
 faceD (q 0) (q 1) (q 2) (q 3) (q 4) (q 5)=48*V*(c*V)^3*(G*r)^2*R0*J*ell:=by
 simp [splitRowPhysical,faceD]
 ring
theorem splitRow_P (c V J G R0 T0 ell r:R):let q:=splitRowPhysical c V J G R0 T0 ell r
 faceP (q 0) (q 1) (q 2) (q 3)=0:=by simp [splitRowPhysical,faceP];ring
theorem splitRow_L (c V J G R0 T0 ell r d:R):let q:=splitRowPhysical c V J G R0 T0 ell r
 faceL (q 0) (q 1) d (rowM q) (q 4) (q 5)=
 4*V*(c*V)^2*(G*r)^2*J*(16*V*J-3*d*ell^2*T0):=by
 dsimp only
 rw [splitRow_m]
 simp [splitRowPhysical,faceL]
 ring
theorem splitJ0_R_T_relation (d ell V B:R):16*V*splitJ0 d ell-3*d*ell^2*splitT0 d ell V B=12*splitR0 d ell V B:=by
 unfold splitJ0 splitT0 splitR0
 ring
theorem splitRow_L_relation (c V J G R0 T0 ell r d:R)(h:16*V*J-3*d*ell^2*T0=12*R0):
 let q:=splitRowPhysical c V J G R0 T0 ell r
 (c*V)*ell*faceL (q 0) (q 1) d (rowM q) (q 4) (q 5)=faceD (q 0) (q 1) (q 2) (q 3) (q 4) (q 5):=by
 dsimp only
 rw [splitRow_L,splitRow_D,h]
 ring
def splitFaceData (c V J G R0 T0 ell r D L:R):Fin 6→R:=
 let q:=splitRowPhysical c V J G R0 T0 ell r
 ![faceF0 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) L,D*q 2,D*q 4,
   faceG0 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) L,D*q 3,D*q 5]
def splitFacePlus (V j:R)(f:Fin 6→R):Fin 3→R:=fun k=>V*f ⟨k,by omega⟩+j*f ⟨k+3,by omega⟩
def splitFaceMinus (V j:R)(f:Fin 6→R):Fin 3→R:=fun k=>V*f ⟨k,by omega⟩-j*f ⟨k+3,by omega⟩
theorem splitFacePlus_exact (c V J G R0 T0 ell r D L:R)(h:(c*V)*ell*L=D):
 let C:=2*V*(c*V)*G*r*D
 splitFacePlus V (c*V) (splitFaceData c V J G R0 T0 ell r D L)=fun k=>C*(![J,0,J*ell]:Fin 3→R) k:=by
 dsimp only
 funext k
 fin_cases k <;> simp [splitFacePlus,splitFaceData,splitRowPhysical,faceF0,faceG0,faceP]
 · linear_combination (2*V*(c*V)*G*r*J)*h
 · ring
 · ring
theorem splitFaceMinus_exact (c V J G R0 T0 ell r D L:R)(h:(c*V)*ell*L=D):
 let C:=2*V*(c*V)*G*r*D
 splitFaceMinus V (c*V) (splitFaceData c V J G R0 T0 ell r D L)=fun k=>C*(![-T0,R0,ell*T0]:Fin 3→R) k:=by
 dsimp only
 funext k
 fin_cases k <;> simp [splitFaceMinus,splitFaceData,splitRowPhysical,faceF0,faceG0,faceP]
 · linear_combination (-2*V*(c*V)*G*r*T0)*h
 · ring
 · ring
#print axioms splitRow_m
#print axioms splitRow_D
#print axioms splitRow_L_relation
#print axioms splitFacePlus_exact
#print axioms splitFaceMinus_exact
end AtlasD6SevenActual

