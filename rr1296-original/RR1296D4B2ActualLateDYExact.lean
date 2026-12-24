import RR1296D4B2ActualLateRawLocality
namespace RR1296D4B2ActualLateDYExact
open D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalComp36 RR1296D4B2ActualLateCenterPatch RR1296D4B2ActualFinalDYCenter RR1296D4B2ActualLateRawLocality
set_option maxHeartbeats 1500000
lemma actual_late_DY_exact (raw:Fin 364→ℤ)(q:ℕ)(G:Fin 10→PT)(phase:Bool)(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT)(D Y:Fin 9→ℤ)
 (hD:∀k:Fin 9,((rescaleD (fun _=>1) (phasePort phase) (h215Tape (fun _=>1) raw G) (D0Tape (fun _=>1) raw (q:ℤ) G) k).num:ZMod q)=(D k:ZMod q))
 (hY:∀k:Fin 9,((rescaleZ (fun _=>1) (phasePort phase) (h215Tape (fun _=>1) raw G) (lateZ (fun _=>1) raw (q:ℤ) G a b c) k).num:ZMod q)=(Y k:ZMod q)):
 ∃w:Fin 364→ℤ,(∀k,k.val<241→w k=raw k)∧w 241+w 242*(q:ℤ)=1∧w 252+w 253*(q:ℤ)=1∧
 (∀k:Fin 9,(lateDD (fun _=>1) w (q:ℤ) G phase ⟨k.val,by omega⟩).num=D k) ∧
 (lateDD (fun _=>1) w (q:ℤ) G phase 9).num=1 ∧
 ∀k:Fin 9,(lateY (fun _=>1) w (q:ℤ) G phase a b c k).num=Y k:=by
 let x:=rescaleD (fun _=>1) (phasePort phase) (h215Tape (fun _=>1) raw G) (D0Tape (fun _=>1) raw (q:ℤ) G)
 let z:=rescaleZ (fun _=>1) (phasePort phase) (h215Tape (fun _=>1) raw G) (lateZ (fun _=>1) raw (q:ℤ) G a b c)
 obtain ⟨w,hp,h241,h252,hx,hy⟩:=actual_DY_centers_joint raw q x z D Y hD hY
 obtain ⟨H1,H2⟩:=rescaledDY_agree (fun _=>1) raw w (q:ℤ) G phase a b c hp
 refine ⟨w,hp,h241,h252,?_,?_,?_⟩
 · intro k
   unfold lateDD monic9Tape
   simp only [Fin.val_mk,dif_pos k.isLt]
   rw [H1];exact hx k
 · simp [lateDD,monic9Tape,pConst]
 · intro k
   unfold lateY
   rw [H2];exact hy k
#print axioms actual_late_DY_exact
end RR1296D4B2ActualLateDYExact
