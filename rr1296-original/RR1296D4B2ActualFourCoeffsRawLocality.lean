import RR1296D4B2ActualProjectedKernelRawReverse
namespace RR1296D4B2ActualFourCoeffsRawLocality
open Matrix D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6ActualVmat D6ActualProjectedTagOne RR1296D4B2ActualEarlyRawLocality RR1296D4B2ActualProjectedKernelRawReverse
set_option maxHeartbeats 600000
lemma kernelRaw_agree207 (d raw w:Fin 364→ℤ)(M:Matrix (Fin 18) (Fin 18) PT)(F:Matrix (Fin 18) (Fin 6) PT)(h:∀k,k.val<207→w k=raw k):
 kernelRawPort d w M F=kernelRawPort d raw M F:=by
 have H:(fun k:Fin 6=>(pConst (w (reading175 k)):PT))=(fun k:Fin 6=>(pConst (raw (reading175 k)):PT)):=by
  funext k;rw [h (reading175 k) (by unfold reading175;simp;omega)]
 exact congrArg (fun b:Fin 6→PT=>
   let v:=fun i=>uDot d (F i) b
   let dV:=D6LiteralAdjMV.adjmvPort d M v
   Sum.elim (fun i=>pNeg (dV.2 i)) (fun k=>pMul dV.1 (b k))) H
lemma kCenter_agree207 (d raw w:Fin 364→ℤ)(q:ℤ)(M:Matrix (Fin 18) (Fin 18) PT)(F:Matrix (Fin 18) (Fin 6) PT)(h:∀k,k.val<207→w k=raw k):
 kCenter d w q M F=kCenter d raw q M F:=by
 funext j
 have hj:(reading183 (j.elim cleft cright)).val<207:=by unfold reading183;simp;omega
 unfold kCenter
 dsimp only
 rw [kernelRaw_agree207 d raw w M F h,h 181 (by decide),h 182 (by decide),h _ hj]
lemma uLane_agree207 (d raw w:Fin 364→ℤ)(q:ℤ)(M:Matrix (Fin 18) (Fin 18) PT)(F:Matrix (Fin 18) (Fin 6) PT)(h:∀k,k.val<207→w k=raw k):
 uLane d w q M F=uLane d raw q M F:=by
 funext i;unfold uLane;rw [kCenter_agree207 d raw w q M F h]
#print axioms kCenter_agree207
#print axioms uLane_agree207
end RR1296D4B2ActualFourCoeffsRawLocality

