import D6SourceSevenNlocalContact
import D6SourceSevenSplitActualProportional
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R T:Type*}[CommRing R][CommRing T]
theorem map_sec (f:R→+*T)(A W:Fin 5→R)(j:Fin 5):
 f (sec A W j)=sec (fun i=>f (A i)) (fun i=>f (W i)) j:=by
 unfold sec secR secQ
 simp [map_sum,map_mul,map_pow]
theorem sec_scale_left (A W:Fin 5→R)(s:R):
 sec (fun j=>s*A j) W=fun j=>s^2*sec A W j:=by
 funext j
 unfold sec secR secQ
 simp [Fin.sum_univ_succ]
 ring
theorem seedFace_weighted (lam U V t h d m D a b e x y z:R):
 seedFace (lam*U) (lam*V) (lam^3*t) (lam^2*h) (lam^3*d) (lam^6*m) (lam^5*D)
 (lam^8*a) (lam^7*b) (lam^6*e) (lam^8*x) (lam^7*y) (lam^6*z)=
 fun j=>lam^28*seedFace U V t h d m D a b e x y z j:=by
 funext j
 fin_cases j <;> simp [seedFace,coreSeed,seedR,seedI,seedJ,N,psi] <;> ring
theorem faceSeedRow_weighted (lam:R)(row:Fin 8→R):
 faceSeedRow (u2Weighted lam row)=fun j=>lam^28*faceSeedRow row j:=by
 rw [←rowSeedWithFaces_actual,←rowSeedWithFaces_actual]
 unfold rowSeedWithFaces
 rw [rowD4_weighted,rowM_weighted,rowFaces_weighted,rowFaces_weighted,rowFaces_weighted,rowFaces_weighted,rowFaces_weighted,rowFaces_weighted,rowFaces_weighted]
 convert seedFace_weighted lam (row 0) (row 1) (row 6) (row 7) (rowD4 row) (rowM row) (rowFaces row 0) (rowFaces row 1) (rowFaces row 2) (rowFaces row 3) (rowFaces row 4) (rowFaces row 5) (rowFaces row 6) using 2 <;>
 simp [u2Weighted,unit2Weights,unit2FaceWeights]
theorem map_faceSeedRow (f:R→+*T)(row:Fin 8→R)(j:Fin 5):
 f (faceSeedRow row j)=faceSeedRow (fun i=>f (row i)) j:=by
 rw [←rowSeedWithFaces_actual,←rowSeedWithFaces_actual,map_rowSeedWithFaces]
 have he:(fun i=>f (rowFaces row i))=rowFaces (fun i=>f (row i)):=funext (map_rowFaces f row)
 rw [he]
noncomputable def splitPolyRow (lam:R)(row:Fin 8→R)(sh:Fin 8→R[X]):Fin 8→R[X]:=fun i=>C (u2Weighted lam row i)+X*sh i
theorem splitPolyRow_eval (lam:R)(row:Fin 8→R)(sh:Fin 8→R[X])(j:Fin 8):
 (splitPolyRow lam row sh j).eval 0=u2Weighted lam row j:=by simp [splitPolyRow]
theorem splitPolySeed_eval (lam:R)(row:Fin 8→R)(sh:Fin 8→R[X])(j:Fin 5):
 (faceSeedRow (splitPolyRow lam row sh) j).eval 0=lam^28*faceSeedRow row j:=by
 change evalRingHom 0 (faceSeedRow _ j)=_
 rw [map_faceSeedRow]
 have he:(fun i=>evalRingHom 0 (splitPolyRow lam row sh i))=u2Weighted lam row:=funext (splitPolyRow_eval lam row sh)
 rw [he,faceSeedRow_weighted]
theorem splitPolySeed_valid (lam:R)(row:Fin 8→R)(sh:Fin 8→R[X]):cube (faceSeedRow (splitPolyRow lam row sh))=0:=faceSeed_valid _ _ _ _ _ _ _ _
#print axioms map_sec
#print axioms faceSeedRow_weighted
#print axioms splitPolySeed_eval
#print axioms splitPolySeed_valid
end AtlasD6SevenActual

