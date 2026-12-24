import D6GenericActualStart
import D6CleanFourCoeffMap
set_option linter.all false
namespace AtlasD6LabelMaps
open Matrix AtlasD6PortMap AtlasD6PortOpsMap AtlasD6BasisMap AtlasD6VmatMap AtlasD6SupportBankMap AtlasD6FourCoeffMap
open D6FormalActualPorts D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6ActualProjectedTagOne D6ActualVmat D6Tag1ActualUpperPorts
open AtlasD6GenericLabelBasis AtlasD6GenericLabelRows AtlasD6GenericLabelABC AtlasD6GenericLabelPacks
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma labelBasis_map {w:Nat}(C:Fin w→Fin 24→Fin 6→ℤ)(f:A→+*B)(d:Fin 364→A)(u i:PA):
 (basisEval C d u i).map (portMap f)=basisEval C (f∘d) (portMap f u) (portMap f i):=by
 ext r c
 change portMap f (basisEval C d u i r c)=_
 unfold basisEval
 rw [foldFn_map]
 congr 1
 apply congrArg List.ofFn
 funext k
 simp only [Function.comp_apply]; split_ifs <;> simp [*,sourceUS_map,const_map,mul_map,map_intCast]
lemma labelCoeff_map {w:Nat}(C:Fin w→Fin 24→Fin 6→ℤ)(f:A→+*B)(d:Fin 364→A)(a:Fin 24→PA)(r:Fin w)(k:Fin 6):
 portMap f (startCoeff C d a r k)=startCoeff C (f∘d) (portMap f∘a) r k:=by
 unfold startCoeff
 rw [foldFn_map]
 congr 1
 apply congrArg List.ofFn
 funext j
 simp only [Function.comp_apply]; split_ifs <;> simp [*,mul_map,const_map,map_intCast]
lemma labelRead_map {w:Nat}(C:Fin w→Fin 24→Fin 6→ℤ)(f:A→+*B)(d:Fin 364→A)(u i:PA)(a:Fin 24→PA)(r:Fin w):
 portMap f (startRead C d u i a r)=startRead C (f∘d) (portMap f u) (portMap f i) (portMap f∘a) r:=by
 unfold startRead
 rw [foldFn_map]
 congr 1
 apply congrArg List.ofFn
 funext j
 split_ifs <;> simp [*,mul_map,const_map,labelCoeff_map,sourceUS_map]
lemma labelVmat_map {w:Nat}(mon:Fin w→Nat×Fin 3)(f:A→+*B)(d:Fin 364→A)
 (D:(j:Fin 4)→Fin (width j+1)→PA)(z:(j:Fin 4)→Fin (width j)→PA):
 (labelVmat mon d D z).map (portMap f)=labelVmat mon (f∘d) (fun j=>portMap f∘D j) (fun j=>portMap f∘z j):=by
 ext i k
 change portMap f (labelVmat mon d D z i k)=_
 unfold labelVmat
 exact mono_map f d _ _ _ _ _
noncomputable def label_aa (n:Nat)(C:Fin (msize n)→Fin 24→Fin 6→ℤ)(d raw:Fin 364→A)(q:A)
 (D:(j:Fin 4)→Fin (width j+1)→PA)(z:(j:Fin 4)→Fin (width j)→PA)(u i:PA):Fin 24→PA:=
 let V:=sparseProject d (labelVmat (mono n) d D z) (basisEval C d u i) (basisKeep C)
 viaCol (fun j=>(kCenter d raw q (projectedLeft V) (projectedRight V) j).1)
theorem label_aa_map (n:Nat)(C:Fin (msize n)→Fin 24→Fin 6→ℤ)(f:A→+*B)(d raw:Fin 364→A)(q:A)
 (D:(j:Fin 4)→Fin (width j+1)→PA)(z:(j:Fin 4)→Fin (width j)→PA)(u i:PA):
 portMap f∘label_aa n C d raw q D z u i=
 label_aa n C (f∘d) (f∘raw) (f q) (fun j=>portMap f∘D j) (fun j=>portMap f∘z j) (portMap f u) (portMap f i):=by
 let V:=sparseProject d (labelVmat (mono n) d D z) (basisEval C d u i) (basisKeep C)
 let V':=sparseProject (f∘d) (labelVmat (mono n) (f∘d) (fun j=>portMap f∘D j) (fun j=>portMap f∘z j)) (basisEval C (f∘d) (portMap f u) (portMap f i)) (basisKeep C)
 have hV:V.map (portMap f)=V':=by unfold V V';rw [sparse_map,labelVmat_map,labelBasis_map]
 have hm:(projectedLeft V).map (portMap f)=projectedLeft V':=by ext r c;exact congrFun (congrFun hV r) _
 have hf:(projectedRight V).map (portMap f)=projectedRight V':=by ext r c;exact congrFun (congrFun hV r) _
 funext k
 change portMap f (viaCol (fun j=>(kCenter d raw q (projectedLeft V) (projectedRight V) j).1) k)=viaCol (fun j=>(kCenter (f∘d) (f∘raw) (f q) (projectedLeft V') (projectedRight V') j).1) k
 unfold viaCol
 rw [centerK_map,hm,hf]
#print axioms labelBasis_map
#print axioms labelRead_map
#print axioms label_aa_map
end AtlasD6LabelMaps