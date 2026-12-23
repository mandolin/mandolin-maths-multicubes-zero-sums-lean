import D6LabelActualStage
import D6CleanUniversalStage
set_option linter.all false
namespace AtlasD6LabelActualMap
open Matrix D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6ActualVmat D6Tag1CenteredPhysical D6Tag1PhysicalVmat D6ActualProjectedTagOne
open AtlasD6GenericLabelRows AtlasD6BasisMap AtlasD6LabelActualStage AtlasD6LabelMaps AtlasD6LabelHNMaps AtlasD6LabelRootBank AtlasD6LabelRootSupport AtlasD6UniversalStart AtlasD6UniversalStage AtlasD6GenericActualStart AtlasD6GenericLabelPacks AtlasD6GenericLabelBasis AtlasD6GenericLabelFold AtlasD6LabelPacked AtlasD6LabelStageMap AtlasD6StageMap AtlasD6PortMap AtlasD6PortOpsMap AtlasD6VmatMap AtlasD6UpperLaneMap AtlasD6FourMap AtlasD6FourZMap AtlasD6FourVMap AtlasD6KxMap AtlasD6GenericLabelHN GammaActualAllFixedNat
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
noncomputable section
lemma label_U_map (n:Nat)(C:Fin (msize n)→Fin 24→Fin 6→ℤ)(f:A→+*B)(d raw:Fin 364→A)(q:A)
 (D:(j:Fin 4)→Fin (width j+1)→PA)(z:(j:Fin 4)→Fin (width j)→PA)(u i:PA)(j:Fin 4)(k:Fin (width j)):
 portMap f (label_U n C d raw q D z u i j k)=label_U n C (f∘d) (f∘raw) (f q)
   (fun j=>portMap f∘D j) (fun j=>portMap f∘z j) (portMap f u) (portMap f i) j k:=by
 let V:=sparseProject d (labelVmat (mono n) d D z) (basisEval C d u i) (basisKeep C)
 let V':=sparseProject (f∘d) (labelVmat (mono n) (f∘d) (fun j=>portMap f∘D j) (fun j=>portMap f∘z j)) (basisEval C (f∘d) (portMap f u) (portMap f i)) (basisKeep C)
 have hV:V.map (portMap f)=V':=by unfold V V';rw [sparse_map,labelVmat_map,labelBasis_map]
 have hm:(projectedLeft V).map (portMap f)=projectedLeft V':=by ext r c;exact congrFun (congrFun hV r) _
 have hf:(projectedRight V).map (portMap f)=projectedRight V':=by ext r c;exact congrFun (congrFun hV r) _
 change portMap f (uLane d raw q (projectedLeft V) (projectedRight V) (row j k))=uLane (f∘d) (f∘raw) (f q) (projectedLeft V') (projectedRight V') (row j k)
 rw [uLane_map,hm,hf]
variable (x:Tag)(C:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(s:Start A)
set_option maxHeartbeats 650000 in
lemma lF_map (f:A→+*B)(d:Fin 364→A)(j:Fin 4):
 rawFibreMap f (lF x C s d j)=lF x C (mapStart f s) (f∘d) j:=by
 apply fibre_ext
 · funext k
   exact fourD_map f d s.raw s.q s.pts j (Fin.cast (by have:=width_pos_tag1 j;omega) k)
 · funext k
   simp only [rawFibreMap,lF,labelPackedFibre,mapStart,Function.comp_apply]
   change portMap f (label_U x.n C d s.raw s.q (fourStageD d s.raw s.q s.pts)
      (fourStageZ d s.raw s.q s.pts) (lu s d) (li s d) j (Fin.cast (by have:=width_pos_tag1 j;omega) k))=_
   rw [label_U_map,lu_map,li_map]
   have hD:(fun j=>portMap f∘fourStageD d s.raw s.q s.pts j)=fourStageD (f∘d) (f∘s.raw) (f s.q) (portFourMap f s.pts):=by funext j k;exact fourD_map f d s.raw s.q s.pts j k
   have hZ:(fun j=>portMap f∘fourStageZ d s.raw s.q s.pts j)=fourStageZ (f∘d) (f∘s.raw) (f s.q) (portFourMap f s.pts):=by funext j k;exact fourZ_map f d s.raw s.q s.pts j k
   rw [hD,hZ];rfl
 · funext k
   exact fourZ_map f d s.raw s.q s.pts j (Fin.cast (by have:=width_pos_tag1 j;omega) k)
 · funext k
   exact fourV_map f d s.raw s.q s.pts j (Fin.cast (by have:=width_pos_tag1 j;omega) k)
#print axioms lF_map
end
end AtlasD6LabelActualMap