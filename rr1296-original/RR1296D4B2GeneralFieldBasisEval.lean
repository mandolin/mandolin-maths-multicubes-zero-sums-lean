import RR1296D4B2ActualFieldBasisRead
import RR1296D4B2GeneralLabelBasisColumns
import D6GenericLabelBasis
namespace RR1296D4B2GeneralFieldBasisEval
open Matrix D6FormalActualPorts D6LiteralTapes D6Tag1ActualBasisPort
open GammaActualFixedBasis GammaActualKxLane D6Tag1ActualBasis AtlasD6GenericLabelBasis RR1296D4B2ActualFieldBasisRead
set_option maxHeartbeats 1200000
lemma general_basisEval_field {K:Type*}[Field K]{n:Nat}(B:Fin n→Fin 24→Fin 6→ℤ)(φ:ℤ→+*K)(d:Fin 364→ℤ)(hd:∀i,φ (d i)≠0)(u i:Port (Fin 364) ℤ):
 (basisEval B d u i).map (D6FormalActualPorts.value φ d)=fixedEval (D6FormalActualPorts.value φ d u) (D6FormalActualPorts.value φ d i) (basisData B):=by
 ext r c
 change D6FormalActualPorts.value φ d ((List.ofFn fun k:Fin 6=>
  if B r c k=0 then pConst 0 else pMul (pConst (B r c k:ℤ)) (sourceUS u i k)).foldl (pAdd d) (pConst 0))=_
 rw [fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
 unfold fixedEval GammaActualKxLane.value basisData
 apply Finset.sum_congr rfl
 intro k _
 by_cases hk:B r c k=0 <;> simp [hk,value_const,value_mul,liftSix,sourceUS_value_field]
lemma general_basisKeep_zero_field {K:Type*}[Field K]{n:Nat}(B:Fin n→Fin 24→Fin 6→ℤ)(φ:ℤ→+*K)(d:Fin 364→ℤ)(hd:∀i,φ (d i)≠0)(u i:Port (Fin 364) ℤ)(r:Fin n)(c:Fin 24)
 (hk:basisKeep B r c=false):D6FormalActualPorts.value φ d (basisEval B d u i r c)=0:=by
 have hz:∀k:Fin 6,B r c k=0:=by simpa [basisKeep] using hk
 have HE:=congrArg (fun M:Matrix (Fin n) (Fin 24) K=>M r c) (general_basisEval_field B φ d hd u i)
 change D6FormalActualPorts.value φ d (basisEval B d u i r c)=_ at HE
 rw [HE]
 simp [fixedEval,GammaActualKxLane.value,basisData,liftSix,hz]
#print axioms general_basisEval_field
#print axioms general_basisKeep_zero_field
end RR1296D4B2GeneralFieldBasisEval
