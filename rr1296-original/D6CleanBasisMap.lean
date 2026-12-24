import D6CleanFourZMap
namespace AtlasD6BasisMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap D6FormalActualPorts D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6Tag1CenteredPhysical Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma sourceUS_map (f:A→+*B)(u i:PA)(k:Fin 6):
 portMap f (sourceUS u i k)=sourceUS (portMap f u) (portMap f i) k := by
 fin_cases k
 · exact (const_map f (1:A)).trans (congrArg pConst (map_one f))
 · rfl
 · exact mul_map f u u
 · rfl
 · exact mul_map f i u
 · change portMap f (pMul (pMul i u) u)=_;rw [mul_map,mul_map];rfl
lemma sourceBasis_map (f:A→+*B)(d:Fin 364→A)(u i:PA):
 (sourceBasisEval d u i).map (portMap f)=sourceBasisEval (f∘d) (portMap f u) (portMap f i) := by
 ext r c
 change portMap f (sourceBasisEval d u i r c)=_
 unfold sourceBasisEval
 rw [foldFn_map]
 congr 1
 apply congrArg List.ofFn
 funext k
 simp only [Function.comp_apply]; split_ifs <;> simp [*,sourceUS_map,const_map,mul_map]
lemma startCoeff_map (f:A→+*B)(d:Fin 364→A)(a:Fin 24→PA)(r:Fin 30)(k:Fin 6):
 portMap f (startCoeff d a r k)=startCoeff (f∘d) (portMap f∘a) r k := by
 unfold startCoeff
 rw [foldFn_map]
 congr 1
 apply congrArg List.ofFn
 funext j
 simp only [Function.comp_apply]; split_ifs <;> simp [*,mul_map,const_map]
lemma startRead_map (f:A→+*B)(d:Fin 364→A)(u i:PA)(a:Fin 24→PA)(r:Fin 30):
 portMap f (startRead d u i a r)=startRead (f∘d) (portMap f u) (portMap f i) (portMap f∘a) r := by
 unfold startRead
 rw [foldFn_map]
 congr 1
 apply congrArg List.ofFn
 funext j
 split_ifs <;> simp [*,mul_map,const_map,startCoeff_map,sourceUS_map]
lemma sparse_map (f:A→+*B)(d:Fin 364→A){r w c:Nat}(V:Matrix (Fin r) (Fin w) PA)(C:Matrix (Fin w) (Fin c) PA)(keep:Fin w→Fin c→Bool):
 (sparseProject d V C keep).map (portMap f)=sparseProject (f∘d) (V.map (portMap f)) (C.map (portMap f)) keep := by
 ext i j
 change portMap f (sparseProject d V C keep i j)=_
 unfold sparseProject
 rw [foldFn_map]
 congr 1
 apply congrArg List.ofFn
 funext k
 simp only [Function.comp_apply]; split_ifs <;> simp [*,mul_map,const_map]
lemma dot_map (f:A→+*B)(d:Fin 364→A){n:Nat}(x y:Fin n→PA):
 portMap f (uDot d x y)=uDot (f∘d) (portMap f∘x) (portMap f∘y) := by
 unfold uDot
 rw [foldFn_map]
 congr 1
 apply congrArg List.ofFn
 funext k
 exact mul_map f _ _
#print axioms sourceBasis_map
#print axioms startRead_map
#print axioms sparse_map
end AtlasD6BasisMap