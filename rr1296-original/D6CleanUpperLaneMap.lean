import D6CleanFourCoeffMap
namespace AtlasD6UpperLaneMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6FourZMap AtlasD6BasisMap AtlasD6VmatMap AtlasD6FourCoeffMap D6FormalActualPorts D6LiteralAdjMV D6Tag1CenteredPhysical D6Tag1ActualUpperPorts D6Tag1ActualProjective D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6ActualProjectedTagOne D6Tag1ActualBasis D6ActualVmat Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma centerK2_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(M:Matrix (Fin 18) (Fin 18) PA)(F:Matrix (Fin 18) (Fin 6) PA)(j:Fin 18⊕Fin 6):
 portMap f (kCenter d raw q M F j).2=(kCenter (f∘d) (f∘raw) (f q) (M.map (portMap f)) (F.map (portMap f)) j).2 := by
 unfold kCenter
 have h:=congrArg Prod.snd (center_map f d 181 (kernelRawPort d raw M F j) q (raw 181) (raw 182) (raw (reading183 (j.elim cleft cright))))
 rw [kernel_map] at h
 exact h
lemma uLane_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(M:Matrix (Fin 18) (Fin 18) PA)(F:Matrix (Fin 18) (Fin 6) PA)(i:Fin 18):
 portMap f (uLane d raw q M F i)=uLane (f∘d) (f∘raw) (f q) (M.map (portMap f)) (F.map (portMap f)) i := by
 unfold uLane
 rw [dot_map]
 congr 1
 · funext k;simp only [Function.comp_apply];split <;> rfl
 · funext k;simp only [Function.comp_apply];split <;> rw [centerK2_map]
theorem actual_uLane_at (f:A→+*B)(d raw:Fin 364→A)(q:A)(P:FourLowerPorts A)(u i:PA)(j:Fin 4)(k:Fin (width j)):
 portMap f ((realFourCoeffs d raw q P u i).u j k)=(realFourCoeffs (f∘d) (f∘raw) (f q) (portFourMap f P) (portMap f u) (portMap f i)).u j k := by
 let V:=sparseProject d (physicalVmat d (fourStageD d raw q P) (fourStageZ d raw q P)) (sourceBasisEval d u i) frozenKeep
 let V':=sparseProject (f∘d) (physicalVmat (f∘d) (fourStageD (f∘d) (f∘raw) (f q) (portFourMap f P)) (fourStageZ (f∘d) (f∘raw) (f q) (portFourMap f P))) (sourceBasisEval (f∘d) (portMap f u) (portMap f i)) frozenKeep
 have hD:(fun j=>portMap f∘fourStageD d raw q P j)=fourStageD (f∘d) (f∘raw) (f q) (portFourMap f P):=by funext j k;exact fourD_map f d raw q P j k
 have hz:(fun j=>portMap f∘fourStageZ d raw q P j)=fourStageZ (f∘d) (f∘raw) (f q) (portFourMap f P):=by funext j k;exact fourZ_map f d raw q P j k
 have hV:V.map (portMap f)=V':=by unfold V V';rw [sparse_map,Vmat_map,hD,hz,sourceBasis_map]
 have hm:(projectedLeft V).map (portMap f)=projectedLeft V':=by ext r c;exact congrFun (congrFun hV r) _
 have hf:(projectedRight V).map (portMap f)=projectedRight V':=by ext r c;exact congrFun (congrFun hV r) _
 simp only [realFourCoeffs,uLane_map]
 exact congrArg₂ (fun M F=>uLane (f∘d) (f∘raw) (f q) M F (D6ActualVmat.row j k)) hm hf

theorem actual_uLane_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(P:FourLowerPorts A)(u i:PA):
 (fun j:Fin 4=>portMap f∘(realFourCoeffs d raw q P u i).u j)=(realFourCoeffs (f∘d) (f∘raw) (f q) (portFourMap f P) (portMap f u) (portMap f i)).u := by
 funext j k;exact actual_uLane_at f d raw q P u i j k
#print axioms actual_uLane_map
end AtlasD6UpperLaneMap

