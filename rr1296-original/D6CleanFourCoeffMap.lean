import D6CleanVmatMap
namespace AtlasD6FourCoeffMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6FourZMap AtlasD6BasisMap AtlasD6VmatMap D6FormalActualPorts D6LiteralAdjMV D6Tag1CenteredPhysical D6Tag1ActualUpperPorts D6Tag1ActualProjective D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6ActualProjectedTagOne D6Tag1ActualBasis Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma kernel_map (f:A→+*B)(d raw:Fin 364→A)(M:Matrix (Fin 18) (Fin 18) PA)(F:Matrix (Fin 18) (Fin 6) PA)(j:Fin 18⊕Fin 6):
 portMap f (kernelRawPort d raw M F j)=kernelRawPort (f∘d) (f∘raw) (M.map (portMap f)) (F.map (portMap f)) j := by
 let b:=fun k=>pConst (I:=Fin 364) (raw (reading175 k))
 let b':=fun k=>pConst (I:=Fin 364) (f (raw (reading175 k)))
 let v:=fun i=>uDot d (F i) b
 let v':=fun i=>uDot (f∘d) ((F.map (portMap f)) i) b'
 have hb:portMap f∘b=b':=by funext j;exact const_map f _
 have hv:portMap f∘v=v':=by
   funext j;change portMap f (uDot d (F j) b)=_;rw [dot_map,hb];rfl
 cases j with
 | inl i =>
   change portMap f (pNeg ((adjmvPort d M v).2 i))=pNeg ((adjmvPort (f∘d) (M.map (portMap f)) v').2 i)
   rw [neg_map,adjport_map,hv]
 | inr k =>
   change portMap f (pMul (adjmvPort d M v).1 (b k))=pMul (adjmvPort (f∘d) (M.map (portMap f)) v').1 (b' k)
   rw [mul_map,detport_map,hv]
   exact congrArg (pMul (adjmvPort (f∘d) (M.map (portMap f)) v').1) (congrFun hb k)
lemma centerK_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(M:Matrix (Fin 18) (Fin 18) PA)(F:Matrix (Fin 18) (Fin 6) PA)(j:Fin 18⊕Fin 6):
 portMap f (kCenter d raw q M F j).1=(kCenter (f∘d) (f∘raw) (f q) (M.map (portMap f)) (F.map (portMap f)) j).1 := by
 unfold kCenter
 have h:=congrArg Prod.fst (center_map f d 181 (kernelRawPort d raw M F j) q (raw 181) (raw 182) (raw (reading183 (j.elim cleft cright))))
 rw [kernel_map] at h
 exact h
theorem actual_aa_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(P:FourLowerPorts A)(u i:PA):
 portMap f∘(realFourCoeffs d raw q P u i).aa=(realFourCoeffs (f∘d) (f∘raw) (f q) (portFourMap f P) (portMap f u) (portMap f i)).aa := by
 let V:=sparseProject d (physicalVmat d (fourStageD d raw q P) (fourStageZ d raw q P)) (sourceBasisEval d u i) frozenKeep
 let V':=sparseProject (f∘d) (physicalVmat (f∘d) (fourStageD (f∘d) (f∘raw) (f q) (portFourMap f P)) (fourStageZ (f∘d) (f∘raw) (f q) (portFourMap f P))) (sourceBasisEval (f∘d) (portMap f u) (portMap f i)) frozenKeep
 have hD:(fun j=>portMap f∘fourStageD d raw q P j)=fourStageD (f∘d) (f∘raw) (f q) (portFourMap f P):=by funext j k;exact fourD_map f d raw q P j k
 have hz:(fun j=>portMap f∘fourStageZ d raw q P j)=fourStageZ (f∘d) (f∘raw) (f q) (portFourMap f P):=by funext j k;exact fourZ_map f d raw q P j k
 have hV:V.map (portMap f)=V':=by unfold V V';rw [sparse_map,Vmat_map,hD,hz,sourceBasis_map]
 have hm:(projectedLeft V).map (portMap f)=projectedLeft V':=by ext r c;exact congrFun (congrFun hV r) _
 have hf:(projectedRight V).map (portMap f)=projectedRight V':=by ext r c;exact congrFun (congrFun hV r) _
 funext k
 change portMap f (viaCol (fun j=>(kCenter d raw q (projectedLeft V) (projectedRight V) j).1) k)=viaCol (fun j=>(kCenter (f∘d) (f∘raw) (f q) (projectedLeft V') (projectedRight V') j).1) k
 unfold viaCol
 rw [centerK_map,hm,hf]
#print axioms actual_aa_map
end AtlasD6FourCoeffMap