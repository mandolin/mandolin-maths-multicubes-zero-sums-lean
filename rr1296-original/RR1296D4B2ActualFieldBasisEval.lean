import RR1296D4B2ActualFieldBasisRead
import RR1296D4B2ActualProjectedKernelRawReverse
namespace RR1296D4B2ActualFieldBasisEval
open Matrix D6FormalActualPorts D6LiteralTapes D6Tag1ActualBasisPort D6Tag1CenteredPhysical D6Tag1ActualBasis GammaActualFixedBasis GammaActualKxLane RR1296D4B2ActualFieldBasisRead
set_option maxHeartbeats 1200000
lemma sourceBasisEval_value_field {K:Type*}[Field K](φ:ℤ→+*K)(d:Fin 364→ℤ)(hd:∀i,φ (d i)≠0)(u i:Port (Fin 364) ℤ):
 (sourceBasisEval d u i).map (D6FormalActualPorts.value φ d)=
 fixedEval (D6FormalActualPorts.value φ d u) (D6FormalActualPorts.value φ d i) sourceBasis:=by
 ext r c
 change D6FormalActualPorts.value φ d ((List.ofFn fun k:Fin 6=>
  if D6Tag1ActualBasis.B r c k=0 then pConst 0 else pMul (pConst (D6Tag1ActualBasis.B r c k:ℤ)) (sourceUS u i k)).foldl (pAdd d) (pConst 0))=_
 rw [fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
 unfold fixedEval GammaActualKxLane.value sourceBasis
 apply Finset.sum_congr rfl
 intro k _
 by_cases hk:D6Tag1ActualBasis.B r c k=0
 · simp [hk,value_const,liftSix]
 · simp [hk,value_const,value_mul,liftSix,sourceUS_value_field]
lemma sourceBasisEval_keep_zero_field {K:Type*}[Field K](φ:ℤ→+*K)(d:Fin 364→ℤ)(hd:∀i,φ (d i)≠0)(u i:Port (Fin 364) ℤ)
 (r:Fin 30)(c:Fin 24)(hk:frozenKeep r c=false):
 D6FormalActualPorts.value φ d (sourceBasisEval d u i r c)=0:=by
 have hz:r∉colSupport c:=by simpa [frozenKeep] using hk
 have HB:=B_zero_outside r c hz
 have H:=congrArg (fun M:Matrix (Fin 30) (Fin 24) K=>M r c) (sourceBasisEval_value_field φ d hd u i)
 change D6FormalActualPorts.value φ d (sourceBasisEval d u i r c)=_ at H
 rw [H]
 simp [fixedEval,GammaActualKxLane.value,sourceBasis,HB,liftSix]
#print axioms sourceBasisEval_value_field
#print axioms sourceBasisEval_keep_zero_field
end RR1296D4B2ActualFieldBasisEval
