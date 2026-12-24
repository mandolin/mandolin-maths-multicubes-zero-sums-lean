import D6Tag1SameRawFourProduct
namespace RR1296D4B2ActualEarlyRawLocality
open D6FormalActualPorts D6PhysicalMovingInputs D6Tag1ActualProjective D6Tag1ActualUpperPorts
set_option maxHeartbeats 1600000
abbrev PT:=Port (Fin 364) ℤ
lemma projective_agree175 (d raw w:Fin 364→ℤ)(q:ℤ)(j:Fin 4)(x y z E:PT)(h:∀k,k.val<175→w k=raw k):
 projective d w q j x y z E=projective d raw q j x y z E:=by
 have H1:=h (iRead j) (by unfold iRead;simp;omega)
 have H2:=h (iNext j) (by unfold iNext;simp;omega)
 have H3:=h (cRead j) (by unfold cRead;simp;omega)
 have H4:=h (cNext j) (by unfold cNext;simp;omega)
 have H5:=h (rxRead j) (by unfold rxRead;simp;omega)
 have H6:=h (ryRead j) (by unfold ryRead;simp;omega)
 simp only [projective,projectXY,xyStart,projInv,H1,H2,H3,H4,H5,H6,Bool.false_eq_true,if_false,if_true]
lemma realFibre0_agree175 (d raw w:Fin 364→ℤ)(q:ℤ)(x y z E:PT)(u:Fin 3→PT)(h:∀k,k.val<175→w k=raw k):
 realFibre0 d w q x y z E u=realFibre0 d raw q x y z E u:=by
 unfold realFibre0;rw [projective_agree175 d raw w q 0 x y z E h]
lemma realFibre1_agree175 (d raw w:Fin 364→ℤ)(q:ℤ)(x y z E:PT)(u:Fin 3→PT)(h:∀k,k.val<175→w k=raw k):
 realFibre1 d w q x y z E u=realFibre1 d raw q x y z E u:=by
 unfold realFibre1
 rw [projective_agree175 d raw w q 1 x y z E h]
 simp [dt1,y1Inv,invFixed,h 167 (by decide),h 168 (by decide)]
lemma realFibre2_agree175 (d raw w:Fin 364→ℤ)(q:ℤ)(x y z E:PT)(u:Fin 6→PT)(h:∀k,k.val<175→w k=raw k):
 realFibre2 d w q x y z E u=realFibre2 d raw q x y z E u:=by
 unfold realFibre2
 rw [projective_agree175 d raw w q 2 x y z E h]
 simp [x2Inv,invFixed,coefficientD,h 169 (by decide),h 170 (by decide)]
lemma realFibre3_agree175 (d raw w:Fin 364→ℤ)(q:ℤ)(x y z E:PT)(u:Fin 6→PT)(h:∀k,k.val<175→w k=raw k):
 realFibre3 d w q x y z E u=realFibre3 d raw q x y z E u:=by
 unfold realFibre3
 rw [projective_agree175 d raw w q 3 x y z E h]
 simp [dt3,y3Inv,f3Inv,f3Value,invFixed,h 171 (by decide),h 172 (by decide),h 173 (by decide),h 174 (by decide)]
lemma fourStage_agree175 (d raw w:Fin 364→ℤ)(q:ℤ)(P:FourLowerPorts ℤ)(j:Fin 4)(h:∀k,k.val<175→w k=raw k):
 fourStage d w q P j=fourStage d raw q P j:=by
 fin_cases j
 · exact realFibre0_agree175 d raw w q _ _ _ _ _ h
 · exact realFibre1_agree175 d raw w q _ _ _ _ _ h
 · exact realFibre2_agree175 d raw w q _ _ _ _ _ h
 · exact realFibre3_agree175 d raw w q _ _ _ _ _ h
lemma fourStageDZV_agree175 (d raw w:Fin 364→ℤ)(q:ℤ)(P:FourLowerPorts ℤ)(h:∀k,k.val<175→w k=raw k):
 fourStageD d w q P=fourStageD d raw q P ∧ fourStageZ d w q P=fourStageZ d raw q P ∧ fourStageV d w q P=fourStageV d raw q P:=by
 constructor
 · funext j k;unfold fourStageD;rw [fourStage_agree175 d raw w q P j h]
 · constructor
   · funext j k;unfold fourStageZ;rw [fourStage_agree175 d raw w q P j h]
   · funext j k;unfold fourStageV;rw [fourStage_agree175 d raw w q P j h]
#print axioms fourStageDZV_agree175
end RR1296D4B2ActualEarlyRawLocality
