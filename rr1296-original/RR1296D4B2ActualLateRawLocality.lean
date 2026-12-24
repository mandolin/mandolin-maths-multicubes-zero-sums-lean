import RR1296D4B2ActualFinalDYCenter
import D6ActualTag1D0E
namespace RR1296D4B2ActualLateRawLocality
open D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalProjectionZ D6PhysicalComp36 D6LiteralTapes D6LiteralAdjMV RR1296D4B2ActualLateCenterPatch
set_option maxHeartbeats 1000000
lemma lowerLead_agree (d raw w:Fin 364→ℤ)(G:Fin 10→PT)(h:∀k,k.val<241→w k=raw k):
 lowerLeadInv d w (lead215 G)=lowerLeadInv d raw (lead215 G):=by simp only [lowerLeadInv,h 215 (by decide),h 216 (by decide)]
lemma h215_agree (d raw w:Fin 364→ℤ)(G:Fin 10→PT)(h:∀k,k.val<241→w k=raw k):
 h215Tape d w G=h215Tape d raw G:=by unfold h215Tape;rw [lowerLead_agree d raw w G h]
lemma D0_agree (d raw w:Fin 364→ℤ)(q:ℤ)(G:Fin 10→PT)(h:∀k,k.val<241→w k=raw k):
 D0Tape d w q G=D0Tape d raw q G:=by
 unfold D0Tape
 congr 1;funext k
 unfold pair217 lowerD0Center
 rw [lowerLead_agree d raw w G h,h 217 (by decide),h 218 (by decide),h ⟨219+k.val,by omega⟩ (by simp;omega)]
lemma invTape_agree (d raw w:Fin 364→ℤ)(D:ℕ→PT)(R:List PT)(h:∀k,k.val<241→w k=raw k):
 projectInvTape d w D R=projectInvTape d raw D R:=by
 funext k;unfold projectInvTape;rw [h 228 (by decide),h 229 (by decide)]
lemma Z0_agree (d raw w:Fin 364→ℤ)(D:ℕ→PT)(R:List PT)(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT)(h:∀k,k.val<241→w k=raw k):
 Z0Tape d w D R a b c=Z0Tape d raw D R a b c:=by unfold Z0Tape;rw [invTape_agree d raw w D R h]
lemma lateZ_agree (d raw w:Fin 364→ℤ)(q:ℤ)(G:Fin 10→PT)(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT)(h:∀k,k.val<241→w k=raw k):
 lateZ d w q G a b c=lateZ d raw q G a b c:=by
 funext k
 unfold lateZ ZTape
 rw [D0_agree d raw w q G h]
 dsimp only
 rw [Z0_agree d raw w _ _ a b c h]
 unfold centerZ
 rw [h 230 (by decide),h 231 (by decide),h (at230 k) (by unfold at230;simp;omega)]
lemma rescaledDY_agree (d raw w:Fin 364→ℤ)(q:ℤ)(G:Fin 10→PT)(phase:Bool)(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT)(h:∀k,k.val<241→w k=raw k):
 rescaleD d (phasePort phase) (h215Tape d w G) (D0Tape d w q G)=rescaleD d (phasePort phase) (h215Tape d raw G) (D0Tape d raw q G) ∧
 rescaleZ d (phasePort phase) (h215Tape d w G) (lateZ d w q G a b c)=rescaleZ d (phasePort phase) (h215Tape d raw G) (lateZ d raw q G a b c):=by
 rw [h215_agree d raw w G h,D0_agree d raw w q G h,lateZ_agree d raw w q G a b c h];exact ⟨rfl,rfl⟩
#print axioms rescaledDY_agree
end RR1296D4B2ActualLateRawLocality

