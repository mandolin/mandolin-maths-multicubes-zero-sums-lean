import D6LabelActualStageMap
import D6LabelActualClear
set_option linter.all false
namespace AtlasD6LabelLateMap
open D6FormalActualPorts D6LiteralTapes D6LiteralAdjMV D6PhysicalActualELiteral D6PhysicalComp36 D6PhysicalProjectionCenters D6PhysicalProjectionZ D6Tag1ActualUpperPorts
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6FullBankMap AtlasD6FourMap AtlasD6LateDMap AtlasD6LateYMap AtlasD6LateEMap AtlasD6ErrorTapeMap AtlasD6GenericLabelProjection AtlasD6GenericLabelProjErr AtlasD6GenericLabelZEZ AtlasD6GenericLabelYE AtlasD6LabelRootBank
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma labelB_map (n:Nat)(f:A→+*B)(d:Fin 364→A)(a:Fin (n+1)→PA)(b:Fin (n-1)→PA)(c:Fin (n-3)→PA):
 portMap f∘label_B n d a b c=label_B n (f∘d) (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 funext k
 change portMap f (label_B n d a b c k)=_
 unfold label_B
 rw [add_map,neg_map,mulTape_map,mulTape_map,pole_map]
 congr 3
 funext j
 exact mulTape_map f d c c j.val
lemma labelZ0_map (n:Nat)(f:A→+*B)(d raw:Fin 364→A)(D:Nat→PA)(R:List PA)(a:Fin (n+1)→PA)(b:Fin (n-1)→PA)(c:Fin (n-3)→PA):
 portMap f∘label_Z0 n d raw D R a b c=label_Z0 n (f∘d) (f∘raw) (portMap f∘D) (R.map (portMap f)) (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 funext k;change portMap f (label_Z0 n d raw D R a b c k)=_
 unfold label_Z0
 rw [initial_map,List.map_ofFn]
 congr 1
 apply congrArg List.ofFn
 funext j
 rw [Function.comp_apply,mulTape_map,labelB_map,projectInv_map]
lemma lpad {n:Nat}(f:A→+*B)(a:Fin n→PA):portMap f∘padded (List.ofFn a)=padded (List.ofFn (portMap f∘a)):=by
 funext j;rw [Function.comp_apply,padded_map,List.map_ofFn]
lemma labelLateZ_map (n:Nat)(f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA)(a:Fin (n+1)→PA)(b:Fin (n-1)→PA)(c:Fin (n-3)→PA):
 portMap f∘label_lateZ n d raw q G a b c=label_lateZ n (f∘d) (f∘raw) (f q) (portMap f∘G) (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 unfold label_lateZ label_ZTape
 rw [cZ1_map,labelZ0_map,List.map_ofFn,labelR_map,lpad,D0Tape_map]
lemma labelLateY_map (n:Nat)(f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA)(negate:Bool)(a:Fin (n+1)→PA)(b:Fin (n-1)→PA)(c:Fin (n-3)→PA):
 portMap f∘label_lateY n d raw q G negate a b c=label_lateY n (f∘d) (f∘raw) (f q) (portMap f∘G) negate (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 funext j;change portMap f (label_lateY n d raw q G negate a b c j)=_
 unfold label_lateY centerY
 rw [center1,scaleZ_map,phase_map,h215_map,labelLateZ_map];rfl
lemma labelEZ_map (f:A→+*B)(d:Fin 364→A)(q:A)(D:Nat→PA){nb nc:Nat}(b:Fin nb→PA)(c:Fin nc→PA)(E0 Z0 de inv:Fin 9→PA)(ei:PA):
 portMap f∘label_EZ d q D b c E0 Z0 de inv ei=label_EZ (f∘d) (f q) (portMap f∘D) (portMap f∘b) (portMap f∘c) (portMap f∘E0) (portMap f∘Z0) (portMap f∘de) (portMap f∘inv) (portMap f ei):=by
 simp only [label_EZ,remFn_map,addT_map,mt_map,cubeT_map,negT_map,pole_map,sc_map,scalarErr_map,const_map,map_one,cubeErr_map]
lemma labelStageEZ_map (n:Nat)(f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA)(a:Fin (n+1)→PA)(b:Fin (n-1)→PA)(c:Fin (n-3)→PA){l m:Nat}(H:Fin l→PA)(err:Fin m→PA):
 portMap f∘label_stageEZ n d raw q G a b c H err=label_stageEZ n (f∘d) (f∘raw) (f q) (portMap f∘G) (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘H) (portMap f∘err):=by
 unfold label_stageEZ
 rw [labelEZ_map,E0_map,labelZ0_map,cZ2_map,labelZ0_map,projectInv_map,inv2,support_map]
 simp only [List.map_ofFn,labelR_map,lpad,D0Tape_map,zeta_map,tau_map]
 rfl
lemma labelLateE_map (n:Nat)(f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA)(negate:Bool)(a:Fin (n+1)→PA)(b:Fin (n-1)→PA)(c:Fin (n-3)→PA){l m:Nat}(H:Fin l→PA)(err:Fin m→PA):
 portMap f∘label_lateE n d raw q G negate a b c H err=label_lateE n (f∘d) (f∘raw) (f q) (portMap f∘G) negate (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘H) (portMap f∘err):=by
 unfold label_lateE
 rw [Efinal_map,Ef_map,cD2_map,cY2_map,scaleD_fn,scaleZ_fn]
 simp only [lpad,D0Tape_map,lateDf_map,lateDD_map,phase_map,h215_map,tau_map,labelLateZ_map,labelStageEZ_map,jTape_map,peTape_map]
#print axioms labelLateY_map
#print axioms labelLateE_map
end AtlasD6LabelLateMap