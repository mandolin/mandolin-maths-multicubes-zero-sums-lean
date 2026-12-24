import D6SourceGeneralLateScaled
import D6Tag1FrozenABC
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial Matrix D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6ActualVmat D6ActualProjectedTagOne GammaActualFixedBasis GammaActualKxLane
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
def basisEvalGeneral (d:Fin 364→A)(r:Nat)(T:LabelBasis r)(u i:PT):Matrix (Fin ((r+4)+(r+2)+r)) (Fin 24) PT:=
 fun j c=>(List.ofFn fun k:Fin 6=>let t:=T j c k; if t=0 then pConst 0 else pMul (pConst (t:A)) (sourceUS u i k)).foldl (pAdd d) (pConst 0)
def basisKeepGeneral (r:Nat)(T:LabelBasis r)(j:Fin ((r+4)+(r+2)+r))(c:Fin 24):Bool:=decide (∃k:Fin 6,T j c k≠0)
theorem basisEvalGeneral_value (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(r:Nat)(T:LabelBasis r)(u i:PT):
 (basisEvalGeneral d r T u i).map (D6FormalActualPorts.value φ d)=fixedEval (D6FormalActualPorts.value φ d u) (D6FormalActualPorts.value φ d i) (generalBasis r T):=by
 ext j c
 change D6FormalActualPorts.value φ d ((List.ofFn fun k:Fin 6=>if T j c k=0 then pConst 0 else pMul (pConst (T j c k:A)) (sourceUS u i k)).foldl (pAdd d) (pConst 0))=_
 rw [fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
 unfold fixedEval GammaActualKxLane.value generalBasis
 apply Finset.sum_congr rfl
 intro k _
 by_cases hk:T j c k=0 <;> simp [hk,value_const,value_mul,sourceUS_exact]
theorem basisKeepGeneral_mask (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(r:Nat)(T:LabelBasis r)(u i:PT)(j:Fin ((r+4)+(r+2)+r))(c:Fin 24)(hk:basisKeepGeneral r T j c=false):
 D6FormalActualPorts.value φ d (basisEvalGeneral d r T u i j c)=0:=by
 have h:=congrFun (congrFun (basisEvalGeneral_value φ d hd r T u i) j) c
 change D6FormalActualPorts.value φ d (basisEvalGeneral d r T u i j c)=_ at h
 rw [h]
 have hz:∀k,T j c k=0:=by simpa [basisKeepGeneral] using hk
 simp [fixedEval,generalBasis,GammaActualKxLane.value,hz]
def generalMon (r:Nat)(k:Fin ((r+4)+(r+2)+r)):Nat×Fin 3:=
 if k.val<r+4 then (k.val,0) else if k.val<r+4+(r+2) then (k.val-(r+4),1) else (k.val-(r+4+(r+2)),2)
lemma generalMon_A (r:Nat)(j:Fin (r+4)):generalMon r ⟨j.val,by omega⟩=(j.val,0):=by simp [generalMon,j.isLt]
lemma generalMon_B (r:Nat)(j:Fin (r+2)):generalMon r ⟨r+4+j.val,by omega⟩=(j.val,1):=by simp [generalMon,show ¬r+4+j.val<r+4 by omega,show r+4+j.val<r+4+(r+2) by omega]
lemma generalMon_C (r:Nat)(j:Fin r):generalMon r ⟨r+4+(r+2)+j.val,by omega⟩=(j.val,2):=by simp [generalMon,show ¬r+4+(r+2)+j.val<r+4 by omega,show ¬r+4+(r+2)+j.val<r+4+(r+2) by omega]
noncomputable def physicalVmatGeneral (d:Fin 364→A)(r:Nat)(D:(j:Fin 4)→Fin (width j+1)→PT)(z:(j:Fin 4)→Fin (width j)→PT):Matrix (Fin 18) (Fin ((r+4)+(r+2)+r)) PT:=
 fun i k=>let R:=rowE.symm i;monoTape d (D R.1) (z R.1) (generalMon r k).1 (generalMon r k).2 R.2
noncomputable def physicalGeneral {w:Nat}(D z:Fin 4→K[X])(hn:∀ j,(D j).natDegree=width j)(m:Fin w→Nat×Nat)(b:Matrix (Fin w) (Fin 24) K):Matrix (Fin 18) (Fin 24) K:=
 fun j k=>(stacked D z hn m*b) (rowE.symm j) k
theorem projectedRowsGeneral_value (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(r:Nat)
 (D:(j:Fin 4)→Fin (width j+1)→PT)(z:(j:Fin 4)→Fin (width j)→PT)(hm:∀j,(pol φ d (D j)).Monic)(hn:∀j,(pol φ d (D j)).natDegree=width j)
 (basis:Matrix (Fin ((r+4)+(r+2)+r)) (Fin 24) PT)(keep:Fin ((r+4)+(r+2)+r)→Fin 24→Bool)
 (hz:∀i j,keep i j=false→D6FormalActualPorts.value φ d (basis i j)=0):
 (sparseProject d (physicalVmatGeneral d r D z) basis keep).map (D6FormalActualPorts.value φ d)=
 physicalGeneral (fun j=>pol φ d (D j)) (fun j=>pol φ d (z j)) hn (fun j=>((generalMon r j).1,(generalMon r j).2.val)) (basis.map (D6FormalActualPorts.value φ d)):=by
 rw [sparseProject_value φ d hd _ _ _ hz]
 ext i j
 simp only [physicalGeneral,Matrix.mul_apply]
 apply Finset.sum_congr rfl
 intro k _
 let R:=rowE.symm i
 have he:=monoTape_value φ d hd (D R.1) (hm R.1) (hn R.1) (z R.1) (generalMon r k).1 (generalMon r k).2
 have he':=congrArg (fun p:K[X]=>p.coeff R.2.val) he
 simp only [pol,polyOf_coeff,dif_pos R.2.isLt,Function.comp_apply] at he'
 change D6FormalActualPorts.value φ d (monoTape d (D R.1) (z R.1) (generalMon r k).1 (generalMon r k).2 R.2)*D6FormalActualPorts.value φ d (basis k j)=_
 rw [he']
 rfl
#print axioms basisEvalGeneral_value
#print axioms projectedRowsGeneral_value
end AtlasD6SourceCell
