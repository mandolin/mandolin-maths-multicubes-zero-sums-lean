import D6CleanLiftLocality
namespace AtlasD6ActualLiftLocality
open AtlasD6PortLocality AtlasD6BasisLocality AtlasD6ProjectedLocality AtlasD6SupportLocality AtlasD6PrimitiveLocality AtlasD6AdjLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6FourCoeffLocality AtlasD6LiftLocality AtlasD6InitialHLocality D6FormalActualPorts D6LiteralAdjMV D6Tag1CenteredPhysical D6Tag1ActualUpperPorts D6Tag1ActualProjective D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6ActualProjectedTagOne D6Tag1ActualBasis Matrix
open AtlasD6StartupErrorPorts D6PhysicalH0Exact
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
theorem actual_fourAA_local (raw:Fin 364→A)(q:A)(P:FourLowerPorts A)(u i:(Fin 364→A)→PT)
 (hX:∀j,DenSupport Early (P.x j))(hY:∀j,DenSupport Early (P.y j))(hZ:∀j,DenSupport Early (P.z j))
 (hu:Local Early u)(hi:Local Early i)(k:Fin 24):
 Local Early (fun d=>(realFourCoeffs d raw q P (u d) (i d)).aa k) := by
 let V:=fun d=>sparseProject d (physicalVmat d (fourStageD d raw q P) (fourStageZ d raw q P)) (sourceBasisEval d (u d) (i d)) frozenKeep
 have hV:∀r c,Local Early (fun d=>V d r c):=fun r c=>sparseProject_local _ _ _ 
    (physicalVmat_local _ _ (fourD_local raw q P hY hZ) (fourZ_local raw q P hX hY hZ))
    (sourceBasis_local u i hu hi) r c
 let M:=fun d=>projectedLeft (V d)
 let F:=fun d=>projectedRight (V d)
 have hM:∀r c,Local Early (fun d=>M d r c):=fun r c=>hV r _
 have hF:∀r c,Local Early (fun d=>F d r c):=fun r c=>hV r _
 let aa:=fun d=>viaCol (fun k=>(kCenter d raw q (M d) (F d) k).1)
 have ha:∀k,Local Early (fun d=>aa d k):=fun k=>centerK_local raw q M F (by change 181<207; decide) hM hF _
 exact ha k
lemma pow_local' {S:Fin 364→Prop}(x:(Fin 364→A)→PT)(hx:Local S x)(n:Nat):
 Local S (fun d=>pPow (x d) n) := by
 refine ⟨?_,fun d e h=>congrArg (fun a=>pPow a n) (hx.2 d e h)⟩
 intro d i hi
 simp [pPow,hx.1 d i hi]
lemma i_local (raw:Fin 364→A)(q b bI:A):Local Early (fun d=>actual_i_from_lower d raw q b bI) :=
 (center_local 139 (by change 139<207;decide) q (raw 139) (raw 140) (raw 142)
 (fun d=>pMul (fixedLead137 d raw q b).1 (pConst bI))
 (mul_local (inverse_local 137 (by change 137<207;decide) (raw 137) (raw 138) (fun _=>pConst b) (const_local Early b)).1 (const_local Early bI))).1
lemma eu_local (raw:Fin 364→A)(q b bU eU:A):Local Early (fun d=>euPort d raw q b bU eU) := by
 have H:=inverse_local 137 (by change 137<207;decide) (raw 137) (raw 138) (fun _=>pConst b) (const_local Early b)
 have hU:=mul_local H.1 (const_local Early bU)
 have hdu:Local Early (fun d=>(physCenter d 139 (pMul (fixedLead137 d raw q b).1 (pConst bU)) q (raw 139) (raw 140) (raw 141)).2):=
   (center_local 139 (by change 139<207;decide) q (raw 139) (raw 140) (raw 141) _ hU).2
 have hqt:=mul_local (const_local Early q) H.2
 have hqdu:=mul_local (const_local Early q) hdu
 exact add_local (add_local (mul_local (pow_local' _ H.1 3) (const_local Early eU))
   (mul_local (mul_local (const_local Early 2) H.2) (add_local (const_local Early 3) (mul_local hqt (add_local (const_local Early 3) hqt)))))
   (mul_local hdu (add_local (mul_local (const_local Early 3) (pow_local' _ hU 2))
     (mul_local hqdu (add_local (mul_local (const_local Early 3) hU) hqdu))))
lemma ei_local (raw:Fin 364→A)(q b bI eI:A):Local Early (fun d=>eiPort d raw q b bI eI) := by
 have H:=inverse_local 137 (by change 137<207;decide) (raw 137) (raw 138) (fun _=>pConst b) (const_local Early b)
 have hI:=mul_local H.1 (const_local Early bI)
 have hdi:Local Early (fun d=>(physCenter d 139 (pMul (fixedLead137 d raw q b).1 (pConst bI)) q (raw 139) (raw 140) (raw 142)).2):=
   (center_local 139 (by change 139<207;decide) q (raw 139) (raw 140) (raw 142) _ hI).2
 have hqt:=mul_local (const_local Early q) H.2
 have hqdi:=mul_local (const_local Early q) hdi
 exact add_local (add_local (mul_local (pow_local' _ H.1 2) (const_local Early eI))
   (neg_local (mul_local H.2 (add_local (const_local Early 2) hqt))))
   (mul_local hdi (add_local (mul_local (const_local Early 2) hI) hqdi))
open AtlasD6ActualStartupLift
theorem actual_startupG_local (raw:Fin 364→A)(q b bU bI eU eI:A)(P:FourLowerPorts A)
 (hX:∀j,DenSupport Early (P.x j))(hY:∀j,DenSupport Early (P.y j))(hZ:∀j,DenSupport Early (P.z j))(k:Fin 28):
 Local Early (fun d=> let u:=actual_u_from_lower d raw q b bU
  let i:=actual_i_from_lower d raw q b bI
  (lift d u i (pConst q) (euPort d raw q b bU eU) (eiPort d raw q b bI eI) (realFourCoeffs d raw q P u i).aa).1 k) := by
 exact lift_G_local _ _ _ _ _ (u_local raw q b bU) (i_local raw q b bI) (const_local Early q)
  (eu_local raw q b bU eU) (ei_local raw q b bI eI) _ 
  (actual_fourAA_local raw q P _ _ hX hY hZ (u_local raw q b bU) (i_local raw q b bI)) k
#print axioms actual_startupG_local
end AtlasD6ActualLiftLocality