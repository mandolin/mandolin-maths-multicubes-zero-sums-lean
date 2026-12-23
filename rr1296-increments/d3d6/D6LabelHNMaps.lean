import D6LabelMaps
import D6CleanLiftErrorMap
set_option linter.all false
namespace AtlasD6LabelHNMaps
open AtlasD6LabelMaps AtlasD6GenericLabelHN AtlasD6GenericLabelDV AtlasD6GenericActualStart
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6KxMap AtlasD6PEMap AtlasD6LiftMap AtlasD6PhysicalExpr AtlasD6PhysicalPolyExpr AtlasD6PhysicalLitSource D6Tag1FixedDV D6FormalActualPorts GammaActualAllFixedNat
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
local notation "EX" => PE (Fin 364) A
local notation "EB" => PE (Fin 364) B
local notation "KA" => PhysicalKx (Fin 364) A
lemma labelPH_map (f:A→+*B)(x:Tag):peMap f∘(labelPH x:Nat→EX)=(labelPH x:Nat→EB):=by
 simp only [labelPH,pMulE_map,pwr_map,litPE_map,quartic_map,block9_map,pAddE_map]
lemma labelPackPE_map {w:Nat}(ab:Fin w→Nat×Nat)(C:Fin w→Fin 24→Fin 6→ℤ)(f:A→+*B)(d:Fin 364→A)(a:Fin 24→PA)(b:Nat):
 peMap f∘labelPackPE ab C d a b=labelPackPE ab C (f∘d) (portMap f∘a) b:=by
 funext k
 simp only [Function.comp_apply,labelPackPE,sums_map,List.map_map]
 congr 1
 apply List.map_congr_left
 intro r hr
 by_cases h:(ab r).2=b ∧ (ab r).1=k
 · simp [h,labelStartPE,peMap,kxMap,const_map];funext j;exact labelCoeff_map C f d a r j
 · simp [h,zlit_map]
lemma labelNPE_map {w:Nat}(ab:Fin w→Nat×Nat)(C:Fin w→Fin 24→Fin 6→ℤ)(f:A→+*B)(d:Fin 364→A)(a:Fin 24→PA):
 peMap f∘labelNPE ab C d a=labelNPE ab C (f∘d) (portMap f∘a):=by
 simp only [labelNPE,pNorE_map,pP_map,labelPackPE_map]
lemma labelH_map (x:Tag)(f:A→+*B)(d:Fin 364→A)(u i q eu ei:PA):
 kxMap f∘labelH x d u i q eu ei=labelH x (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei):=by
 funext j
 change kxMap f (replay d u i q eu ei (labelPH x j))=_
 rw [replay_map]
 exact congrArg (replay (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei)) (congrFun (labelPH_map f x) j)
lemma labelN_map {w:Nat}(ab:Fin w→Nat×Nat)(C:Fin w→Fin 24→Fin 6→ℤ)(f:A→+*B)(d:Fin 364→A)(u i q eu ei:PA)(a:Fin 24→PA):
 kxMap f∘labelN ab C d u i q eu ei a=labelN ab C (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei) (portMap f∘a):=by
 funext j
 change kxMap f (replay d u i q eu ei (labelNPE ab C d a j))=_
 rw [replay_map]
 exact congrArg (replay (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei)) (congrFun (labelNPE_map ab C f d a) j)
theorem labelLift_Gmap (f:A→+*B)(d:Fin 364→A)(u i q eu ei:PA)(h tail:Nat)(H N:Nat→KA):
 portMap f∘(labelStartupLift d u i q eu ei h tail H N).1=
 (labelStartupLift (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei) h tail (kxMap f∘H) (kxMap f∘N)).1:=by
 funext j
 unfold labelStartupLift
 rw [Function.comp_apply,kxval_map]
 have hv:=dv_map' f d u i q eu ei H N h 28
 exact congrArg (kxVal (f∘d) (portMap f u) (portMap f i) (portMap f q)) (congrFun hv (h+j.val))
theorem labelLift_Emap (f:A→+*B)(d:Fin 364→A)(u i q eu ei:PA)(h tail:Nat)(H N:Nat→KA):
 portMap f∘(labelStartupLift d u i q eu ei h tail H N).2=
 (labelStartupLift (f∘d) (portMap f u) (portMap f i) (portMap f q) (portMap f eu) (portMap f ei) h tail (kxMap f∘H) (kxMap f∘N)).2:=by
 funext j
 unfold labelStartupLift
 simp only [Function.comp_apply]
 have hv:=dv_map' f d u i q eu ei H N h 28
 by_cases hj:j.val<h
 · simp only [hj,if_true]
   exact congrArg PhysicalKx.e (congrFun hv j.val)
 · simp only [hj,if_false]
   by_cases hk:h+28≤j.val <;> simp [hk,kxMap,const_map]
#print axioms labelH_map
#print axioms labelN_map
#print axioms labelLift_Gmap
#print axioms labelLift_Emap
end AtlasD6LabelHNMaps