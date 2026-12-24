import RR1296D4B2MasterRawVecProducts
import RR1296D4B2MasterFastRawMul
namespace RR1296D4B2MasterFastRawVec
open RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawSteps RR1296D4B2MasterRawVecProducts RR1296D4B2MasterFastRawMul
def fstep2 (D v:RV 2):RV 2:=![-fastMul (v 1) (D 0),v 0-fastMul (v 1) (D 1)]
def fstep4 (D v:RV 4):RV 4:=![-fastMul (v 3) (D 0),v 0-fastMul (v 3) (D 1),v 1-fastMul (v 3) (D 2),v 2-fastMul (v 3) (D 3)]
def fvScale {d:Nat}(a:Raw)(v:RV d):RV d:=fun j=>fastMul a (v j)
def fvMul {d:Nat}(step:RV d→RV d)(p q:RV d):RV d:=
 ∑k:Fin d,fvScale (q k) (iter step p k.val)
lemma fstep2_eq (D v:RV 2):fstep2 D v=step2 D v:=by simp [fstep2,step2,fastMul_raw]
lemma fstep4_eq (D v:RV 4):fstep4 D v=step4 D v:=by simp [fstep4,step4,fastMul_raw]
lemma fvScale_eq {d:Nat}(a:Raw)(v:RV d):fvScale a v=vscale a v:=by funext j;exact fastMul_raw a (v j)
lemma fvMul_eq {d:Nat}(stept step:RV d→RV d)(H:stept=step)(p q:RV d):
 fvMul stept p q=vMul step p q:=by simp [fvMul,vMul,H,fvScale_eq]
lemma fvMul4_eq (D p q:RV 4):fvMul (fstep4 D) p q=vMul (step4 D) p q:=by
 apply fvMul_eq;funext v;exact fstep4_eq D v
#print axioms fvMul4_eq
end RR1296D4B2MasterFastRawVec

