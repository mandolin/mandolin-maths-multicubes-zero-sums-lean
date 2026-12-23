import D6CleanProjectedLocality
namespace AtlasD6FourCoeffLocality
open AtlasD6PortLocality AtlasD6BasisLocality AtlasD6ProjectedLocality AtlasD6SupportLocality AtlasD6PrimitiveLocality AtlasD6AdjLocality AtlasD6FourDLocality AtlasD6FourZLocality D6FormalActualPorts D6LiteralAdjMV D6Tag1CenteredPhysical D6Tag1ActualUpperPorts D6Tag1ActualProjective D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6ActualProjectedTagOne D6Tag1ActualBasis Matrix
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
lemma uDot_local {S:Fin 364→Prop}{n:Nat}(x y:(Fin 364→A)→Fin n→PT)
 (hx:∀i,Local S (fun d=>x d i))(hy:∀i,Local S (fun d=>y d i)):
 Local S (fun d=>uDot d (x d) (y d)) := by
 unfold uDot
 apply ofFn_fold_local
 intro j
 exact mul_local (hx j) (hy j)
lemma kernelRaw_local {S:Fin 364→Prop}(raw:Fin 364→A)(M:(Fin 364→A)→Matrix (Fin 18) (Fin 18) PT)
 (F:(Fin 364→A)→Matrix (Fin 18) (Fin 6) PT)
 (hM:∀i j,Local S (fun d=>M d i j))(hF:∀i j,Local S (fun d=>F d i j))(j:Fin 18⊕Fin 6):
 Local S (fun d=>kernelRawPort d raw (M d) (F d) j) := by
 let b:=fun k=>pConst (I:=Fin 364) (raw (reading175 k))
 let v:=fun d i=>uDot d (F d i) b
 have hb:∀k,Local S (fun _=>b k):=fun k=>const_local S _
 have hv:∀i,Local S (fun d=>v d i):=fun i=>uDot_local _ _ (hF i) hb
 cases j with
 | inl i=>exact neg_local (adj_local M v hM hv i)
 | inr k=>exact mul_local (det_local M hM) (hb k)
lemma centerK_local {S:Fin 364→Prop}(raw:Fin 364→A)(q:A)(M:(Fin 364→A)→Matrix (Fin 18) (Fin 18) PT)
 (F:(Fin 364→A)→Matrix (Fin 18) (Fin 6) PT)(h181:S 181)
 (hM:∀i j,Local S (fun d=>M d i j))(hF:∀i j,Local S (fun d=>F d i j))(j:Fin 18⊕Fin 6):
 Local S (fun d=>(kCenter d raw q (M d) (F d) j).1) := by
 exact (center_local 181 h181 q (raw 181) (raw 182) (raw (reading183 (j.elim cleft cright))) _ (kernelRaw_local raw M F hM hF j)).1
theorem actual_fourABC_local (raw:Fin 364→A)(q:A)(P:FourLowerPorts A)(u i:(Fin 364→A)→PT)
 (hX:∀j,DenSupport Early (P.x j))(hY:∀j,DenSupport Early (P.y j))(hZ:∀j,DenSupport Early (P.z j))
 (hu:Local Early u)(hi:Local Early i):
 (∀k,Local Early (fun d=>(realFourCoeffs d raw q P (u d) (i d)).a k)) ∧
 (∀k,Local Early (fun d=>(realFourCoeffs d raw q P (u d) (i d)).b k)) ∧
 (∀k,Local Early (fun d=>(realFourCoeffs d raw q P (u d) (i d)).c k)) := by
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
 refine ⟨fun k=>?_,fun k=>?_,fun k=>?_⟩
 · exact startRead_local u i hu hi aa ha _
 · exact startRead_local u i hu hi aa ha _
 · exact startRead_local u i hu hi aa ha _
#print axioms actual_fourABC_local
end AtlasD6FourCoeffLocality