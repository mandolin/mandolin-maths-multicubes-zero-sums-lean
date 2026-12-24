import RR1296D4B2ActualFourCoeffsRawLocality
namespace RR1296D4B2ActualFullCoeffsAgree207
open Matrix D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6ActualVmat D6ActualProjectedTagOne RR1296D4B2ActualEarlyRawLocality RR1296D4B2ActualProjectedKernelRawReverse RR1296D4B2ActualFourCoeffsRawLocality
set_option maxHeartbeats 800000
noncomputable def coeffWithV (d raw:Fin 364→ℤ)(q:ℤ)(V:Matrix (Fin 18) (Fin 24) PT)(u i:PT):RealFourCoeffs ℤ:=
 let M:=projectedLeft V
 let F:=projectedRight V
 let aa:=viaCol (fun k=>(kCenter d raw q M F k).1)
 ⟨aa,(fun j k=>uLane d raw q M F (row j k)),A_pack d u i aa,B_pack d u i aa,C_pack d u i aa⟩
lemma coeffWithV_agree207 (d raw w:Fin 364→ℤ)(q:ℤ)(V:Matrix (Fin 18) (Fin 24) PT)(u i:PT)(h:∀k,k.val<207→w k=raw k):
 coeffWithV d w q V u i=coeffWithV d raw q V u i:=by
 unfold coeffWithV
 dsimp only
 rw [kCenter_agree207 d raw w q _ _ h,uLane_agree207 d raw w q _ _ h]
lemma realFourCoeffs_withV (d raw:Fin 364→ℤ)(q:ℤ)(P:FourLowerPorts ℤ)(u i:PT):
 realFourCoeffs d raw q P u i=coeffWithV d raw q (actualV d raw q P u i) u i:=rfl
lemma actual_realFourCoeffs_agree207 (d raw w:Fin 364→ℤ)(q:ℤ)(P:FourLowerPorts ℤ)(u i:PT)(h:∀k,k.val<207→w k=raw k):
 realFourCoeffs d w q P u i=realFourCoeffs d raw q P u i:=by
 rw [realFourCoeffs_withV,realFourCoeffs_withV,actualV_agree175 d raw w q P u i (fun k hk=>h k (by omega))]
 exact coeffWithV_agree207 d raw w q _ _ _ h
#print axioms actual_realFourCoeffs_agree207
end RR1296D4B2ActualFullCoeffsAgree207
