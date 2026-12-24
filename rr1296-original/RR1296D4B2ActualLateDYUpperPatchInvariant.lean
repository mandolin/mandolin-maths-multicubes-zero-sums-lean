import RR1296D4B2ActualLateRawLocality
namespace RR1296D4B2ActualLateDYUpperPatchInvariant
open D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalComp36 RR1296D4B2ActualLateCenterPatch RR1296D4B2ActualLateRawLocality
set_option maxHeartbeats 1500000
lemma actual_lateDY_agree263 (d raw w:Fin 364→ℤ)(q:ℤ)(G:Fin 10→PT)(phase:Bool)(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT)(h:∀k,k.val<263→w k=raw k):
 lateDD d w q G phase=lateDD d raw q G phase ∧ lateY d w q G phase a b c=lateY d raw q G phase a b c:=by
 obtain ⟨H1,H2⟩:=rescaledDY_agree d raw w q G phase a b c (fun k hk=>h k (by omega))
 constructor
 · unfold lateDD
   rw [H1]
   congr 1
   funext k
   unfold centerD
   rw [h 241 (by decide),h 242 (by decide),h (at241 k) (by unfold at241;simp;omega)]
 · funext k
   unfold lateY
   rw [H2]
   unfold centerY
   rw [h 252 (by decide),h 253 (by decide),h (at252 k) (by unfold at252;simp;omega)]
#print axioms actual_lateDY_agree263
end RR1296D4B2ActualLateDYUpperPatchInvariant
