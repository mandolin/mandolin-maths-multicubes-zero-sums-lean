import D6SourceSevenNstripPhysical
import D6SourceSevenSplitWeightedPoly
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R]
def BslotBase (Y H BB T e b s h:R):Fin 8→R:=![0,Y,Y*H*BB*e,b,H^3*e,s,Y^2*T*e,h]
def VslotBase (Y H BB T e a s h:R):Fin 8→R:=![Y,0,a,Y*H*BB*e,s,H^3*e,Y^2*T*e,h]
def DslotBase (U V X Y L e s:R):Fin 8→R:=![U,V,4*L*e,4*L*s,4*e,4*s,3*(V*e*Y-U*s*X),3*(e*X+s*Y)]
def BslotAlter (Y H e Q:R):R:=Y^5*H^3*e^3*Q
def VslotAlter (Y H e Q:R):R:= -Y^5*H^3*e^3*Q
def faceGTupleVec (d:R×R×R×R×R×R×R):Fin 7→R:=
 ![d.1,d.2.1,d.2.2.1,d.2.2.2.1,d.2.2.2.2.1,d.2.2.2.2.2.1,d.2.2.2.2.2.2]
theorem rowFaces_faceG (row:Fin 8→R):rowFaces row=faceGTupleVec (faceG (row 0) (row 1) (row 2) (row 3) (row 4) (row 5) (row 6) (row 7)):=rfl
theorem BslotBase_faces (Y H BB T e b s h n Q:R)
 (hE:3*H^6+12*BB^3+16*T^2=n*Q):
 rowFaces (BslotBase Y H BB T e b s h)=fun j=>if j=4 then BslotAlter Y H e Q*n else 0:=by
 rw [rowFaces_faceG]
 have hc:=B_const Y H BB T e b s h n Q hE
 change faceGTupleVec (faceG 0 Y (Y*H*BB*e) b (H^3*e) s (Y^2*T*e) h)=_
 rw [hc]
 funext j
 fin_cases j <;> simp [faceGTupleVec,BslotAlter]
theorem VslotBase_faces (Y H BB T e a s h n Q:R)
 (hE:3*H^6+12*BB^3+16*T^2=n*Q):
 rowFaces (VslotBase Y H BB T e a s h)=fun j=>if j=1 then VslotAlter Y H e Q*n else 0:=by
 rw [rowFaces_faceG]
 have hc:=V_const Y H BB T e a s h n Q hE
 change faceGTupleVec (faceG Y 0 a (Y*H*BB*e) s (H^3*e) (Y^2*T*e) h)=_
 rw [hc]
 funext j
 fin_cases j <;> simp [faceGTupleVec,VslotAlter,neg_mul]
theorem DslotBase_faces (U V X Y L e s:R)
 (hE:U^3+V^3+3*(U*X*X+V*Y*Y)+4*L^3=0):
 rowFaces (DslotBase U V X Y L e s)=0:=by
 rw [rowFaces_faceG]
 have hc:=D_const U V X Y L e s hE
 change faceGTupleVec (faceG U V (4*L*e) (4*L*s) (4*e) (4*s) (3*(V*e*Y-U*s*X)) (3*(e*X+s*Y)))=_
 rw [hc]
 funext j
 fin_cases j <;> rfl
noncomputable def correctedFace (lam n alter:R)(idx:Fin 7)(row:Fin 8→R[X]):Fin 7→R[X]:=
 fun j=>rowFaces row j-(if j=idx then C (lam^8*alter)*(C n-X) else 0)
theorem correctedFace_eval0 (lam n alter:R)(idx:Fin 7)(row:Fin 8→R)(sh:Fin 8→R[X])
 (hidx:unit2FaceWeights idx=8)(hf:rowFaces row=fun j=>if j=idx then alter*n else 0)(j:Fin 7):
 (correctedFace lam n alter idx (splitPolyRow lam row sh) j).eval 0=0:=by
 classical
 unfold correctedFace
 rw [eval_sub]
 have hrow:(fun i=>evalRingHom 0 (splitPolyRow lam row sh i))=u2Weighted lam row:=funext (splitPolyRow_eval lam row sh)
 change evalRingHom 0 (rowFaces (splitPolyRow lam row sh) j)-(if j=idx then C (lam^8*alter)*(C n-X) else 0).eval 0=0
 rw [map_rowFaces,hrow,rowFaces_weighted,hf]
 by_cases hj:j=idx
 · subst j
   simp [hidx]
   ring
 · simp [hj]
theorem rawFace_eval0_zero (lam:R)(row:Fin 8→R)(sh:Fin 8→R[X])
 (hf:rowFaces row=0)(j:Fin 7):
 (rowFaces (splitPolyRow lam row sh) j).eval 0=0:=by
 have hrow:(fun i=>evalRingHom 0 (splitPolyRow lam row sh i))=u2Weighted lam row:=funext (splitPolyRow_eval lam row sh)
 change evalRingHom 0 (rowFaces (splitPolyRow lam row sh) j)=0
 rw [map_rowFaces,hrow,rowFaces_weighted,hf]
 simp
theorem faces_X_factor (fs:Fin 7→R[X])(h0:∀j,(fs j).eval 0=0):
 fs=fun j=>X*(fs j).divX:=by
 funext j
 have h:=X_mul_divX_add (fs j)
 rw [coeff_zero_eq_eval_zero,h0,map_zero,add_zero] at h
 exact h.symm
theorem rawSeed_X3_factor (row:Fin 8→R[X])(fs:Fin 7→R[X])(h0:∀j,(fs j).eval 0=0):
 rowSeedWithFaces row fs=fun i=>X^3*rowSeedWithFaces row (fun j=>(fs j).divX) i:=by
 calc
  rowSeedWithFaces row fs=rowSeedWithFaces row (fun j=>X*(fs j).divX):=congrArg (rowSeedWithFaces row) (faces_X_factor fs h0)
  _=fun i=>X^3*rowSeedWithFaces row (fun j=>(fs j).divX) i:=rowSeedWithFaces_scale row _ X
#print axioms BslotBase_faces
#print axioms VslotBase_faces
#print axioms DslotBase_faces
#print axioms correctedFace_eval0
#print axioms rawSeed_X3_factor
end AtlasD6SevenActual

