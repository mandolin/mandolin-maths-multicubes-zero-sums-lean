import D6SourceGeneralProjectedU
import D6CleanFourCoeffMap
set_option linter.all false
namespace AtlasD6SourceCell
open Matrix D6FormalActualPorts AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6BasisMap AtlasD6VmatMap AtlasD6FourCoeffMap D6Tag1CenteredPhysical D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6ActualVmat D6ActualProjectedTagOne
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
local notation "PT" => Port (Fin 364) A
local notation "C0" => Cell (Fin 364) A
lemma basisEvalGeneral_map (f:A→+*B)(d:Fin 364→A)(r:Nat)(T:LabelBasis r)(u i:PT):
 (basisEvalGeneral d r T u i).map (portMap f)=basisEvalGeneral (f∘d) r T (portMap f u) (portMap f i):=by
 ext j c
 change portMap f (basisEvalGeneral d r T u i j c)=_
 unfold basisEvalGeneral
 rw [foldFn_map]
 congr 1
 apply congrArg List.ofFn
 funext k
 simp only [Function.comp_apply];split_ifs <;> simp [*,sourceUS_map,const_map,mul_map]
lemma physicalVmatGeneral_map (f:A→+*B)(d:Fin 364→A)(r:Nat)(D:(j:Fin 4)→Fin (width j+1)→PT)(z:(j:Fin 4)→Fin (width j)→PT):
 (physicalVmatGeneral d r D z).map (portMap f)=physicalVmatGeneral (f∘d) r (fun j=>portMap f∘D j) (fun j=>portMap f∘z j):=by
 ext i k
 unfold physicalVmatGeneral
 exact mono_map f d _ _ _ _ _
lemma actualProjectedGeneral_map (f:A→+*B)(d:Fin 364→A)(r:Nat)(T:LabelBasis r)(D:(j:Fin 4)→Fin (width j+1)→PT)(z:(j:Fin 4)→Fin (width j)→PT)(u i:C0):
 (actualProjectedGeneral d r T D z u i).map (portMap f)=actualProjectedGeneral (f∘d) r T (fun j=>portMap f∘D j) (fun j=>portMap f∘z j) (cellMap f u) (cellMap f i):=by
 unfold actualProjectedGeneral
 rw [sparse_map,physicalVmatGeneral_map,basisEvalGeneral_map,cellMap_port,cellMap_port]
lemma kCenterGeneral_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) PT)(j:Fin 18⊕Fin 6):
 (portMap f (kCenterGeneral d raw q C V j).1,portMap f (kCenterGeneral d raw q C V j).2)=
 kCenterGeneral (f∘d) (f∘raw) (f q) C (V.map (portMap f)) j:=by
 unfold kCenterGeneral
 have h:=center_map f d 181 (kernelRawPort d raw (leftGeneral C V) (rightGeneral C V) j) q (raw 181) (raw 182) (raw (reading183 (C j)))
 rw [kernel_map] at h
 exact h
lemma aaGeneral_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) PT):
 portMap f∘aaGeneral d raw q C V=aaGeneral (f∘d) (f∘raw) (f q) C (V.map (portMap f)):=by
 funext j
 exact congrArg Prod.fst (kCenterGeneral_map f d raw q C V (C.symm j))
lemma uLaneGeneral_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) PT)(i:Fin 18):
 portMap f (uLaneGeneral d raw q C V i)=uLaneGeneral (f∘d) (f∘raw) (f q) C (V.map (portMap f)) i:=by
 unfold uLaneGeneral
 rw [dot_map]
 congr 1
 funext j
 exact congrArg Prod.snd (kCenterGeneral_map f d raw q C V (C.symm j))
#print axioms actualProjectedGeneral_map
#print axioms aaGeneral_map
#print axioms uLaneGeneral_map
end AtlasD6SourceCell
