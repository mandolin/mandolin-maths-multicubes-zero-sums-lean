import RR1296D4B2ActualEarlyRawLocality
import RR1296D4B2ActualPhysicalKernelCenterReverse
namespace RR1296D4B2ActualProjectedKernelRawReverse
open Matrix D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6ActualVmat D6ActualProjectedTagOne RR1296D4B2ActualEarlyRawLocality
set_option maxHeartbeats 2500000
noncomputable def actualV (d raw:Fin 364→ℤ)(q:ℤ)(P:FourLowerPorts ℤ)(u i:PT):Matrix (Fin 18) (Fin 24) PT:=
 sparseProject d (physicalVmat d (fourStageD d raw q P) (fourStageZ d raw q P)) (sourceBasisEval d u i) frozenKeep
lemma actualV_agree175 (d raw w:Fin 364→ℤ)(q:ℤ)(P:FourLowerPorts ℤ)(u i:PT)(h:∀k,k.val<175→w k=raw k):
 actualV d w q P u i=actualV d raw q P u i:=by
 obtain ⟨HD,HZ,HV⟩:=fourStageDZV_agree175 d raw w q P h
 unfold actualV;rw [HD,HZ]
lemma actual_projected_kernel_reverse (raw:Fin 364→ℤ)(q:ℕ)[Fact q.Prime](P:FourLowerPorts ℤ)(u i:PT)(x:Fin 18→ℤ)(y:Fin 6→ℤ)
 (hdet:(((projectedLeft (actualV (fun _=>1) raw (q:ℤ) P u i)).map (fun p=>p.num)).det:ZMod q)≠0)
 (hker:(Int.castRingHom (ZMod q)).mapMatrix ((projectedLeft (actualV (fun _=>1) raw (q:ℤ) P u i)).map (fun p=>p.num))*ᵥ(fun j=>(x j:ZMod q))+
 ((projectedRight (actualV (fun _=>1) raw (q:ℤ) P u i)).map (fun p=>(p.num:ZMod q)))*ᵥ(fun j=>(y j:ZMod q))=0):
 ∃w:Fin 364→ℤ,(∀k,k.val<175→w k=raw k)∧w 181+w 182*(q:ℤ)=1∧
 ∀j:Fin 24,((realFourCoeffs (fun _=>1) w (q:ℤ) P u i).aa j).num=Sum.elim x y (col.symm j):=by
 let V:=actualV (fun _=>1) raw (q:ℤ) P u i
 obtain ⟨w,hp,h181,hx⟩:=RR1296D4B2ActualPhysicalKernelCenterReverse.actual_physical_kernel_center raw q (projectedLeft V) (projectedRight V) x y hdet hker
 refine ⟨w,hp,h181,?_⟩
 intro j
 have HV:=actualV_agree175 (fun _=>1) raw w (q:ℤ) P u i hp
 change (kCenter (fun _=>1) w (q:ℤ) (projectedLeft (actualV (fun _=>1) w (q:ℤ) P u i)) (projectedRight (actualV (fun _=>1) w (q:ℤ) P u i)) (col.symm j)).1.num=_
 rw [HV];exact hx (col.symm j)
#print axioms actual_projected_kernel_reverse
end RR1296D4B2ActualProjectedKernelRawReverse
