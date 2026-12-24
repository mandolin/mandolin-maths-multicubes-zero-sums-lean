import D6SourceGeneralProjectedMap
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6FullBankMap AtlasD6FourMap AtlasD6LateDMap AtlasD6LateYMap AtlasD6ErrorTapeMap AtlasD6LateEMap AtlasD6StageMap D6FormalActualPorts D6LiteralAdjMV D6PhysicalActualELiteral D6PhysicalComp36 D6PhysicalProjectionCenters D6PhysicalProjectionZ D6LiteralTapes D6ActualMovingTwo
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma projectionRGeneral_map (f:A→+*B)(d:Fin 364→A)(r:Nat)(a:Fin (r+4)→PA)(b:Fin (r+2)→PA)(c:Fin r→PA):
 portMap f∘projectionRGeneral d r a b c=projectionRGeneral (f∘d) r (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 funext k;exact (by simp [Function.comp_apply,projectionRGeneral,add_map,neg_map,mulTape_map])
lemma projectionBGeneral_map (f:A→+*B)(d:Fin 364→A)(r:Nat)(a:Fin (r+4)→PA)(b:Fin (r+2)→PA)(c:Fin r→PA):
 portMap f∘projectionBGeneral d r a b c=projectionBGeneral (f∘d) r (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 funext k
 change portMap f (projectionBGeneral d r a b c k)=_
 unfold projectionBGeneral
 rw [add_map,neg_map,mulTape_map,mulTape_map,pole_map]
 congr 3
 funext j
 exact mulTape_map f d c c j.val
lemma Z0General_map (f:A→+*B)(d raw:Fin 364→A)(D:Nat→PA)(R:List PA)(r:Nat)(a:Fin (r+4)→PA)(b:Fin (r+2)→PA)(c:Fin r→PA):
 portMap f∘Z0General d raw D R r a b c=Z0General (f∘d) (f∘raw) (portMap f∘D) (R.map (portMap f)) r (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 funext k;change portMap f (Z0General d raw D R r a b c k)=_
 unfold Z0General
 rw [initial_map,List.map_ofFn]
 congr 1
 apply congrArg List.ofFn
 funext j
 rw [Function.comp_apply,mulTape_map,projectionBGeneral_map,projectInv_map]
lemma lateZGeneral_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA)(r:Nat)(a:Fin (r+4)→PA)(b:Fin (r+2)→PA)(c:Fin r→PA):
 portMap f∘lateZGeneral d raw q G r a b c=lateZGeneral (f∘d) (f∘raw) (f q) (portMap f∘G) r (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 unfold lateZGeneral ZGeneral
 rw [cZ1_map,Z0General_map,List.map_ofFn,projectionRGeneral_map,pad_map,D0Tape_map]
lemma EZGeneral_map (f:A→+*B)(d:Fin 364→A)(q:A)(D:Nat→PA){lb lc:Nat}(b:Fin lb→PA)(c:Fin lc→PA)(E0 Z0 de inv:Fin 9→PA)(ei:PA):
 portMap f∘EZGeneral d q D b c E0 Z0 de inv ei=EZGeneral (f∘d) (f q) (portMap f∘D) (portMap f∘b) (portMap f∘c) (portMap f∘E0) (portMap f∘Z0) (portMap f∘de) (portMap f∘inv) (portMap f ei):=by
 simp only [EZGeneral,remFn_map,addT_map,mt_map,cubeT_map,negT_map,pole_map,sc_map,scalarErr_map,const_map,map_one,cubeErr_map]
lemma stageEZGeneral_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA)(r:Nat)(a:Fin (r+4)→PA)(b:Fin (r+2)→PA)(c:Fin r→PA){l m:Nat}(H:Fin l→PA)(err:Fin m→PA):
 portMap f∘stageEZGeneral d raw q G r a b c H err=stageEZGeneral (f∘d) (f∘raw) (f q) (portMap f∘G) r (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘H) (portMap f∘err):=by
 simp only [stageEZGeneral,EZGeneral_map,E0_map,inv2,support_map,List.map_ofFn,projectionRGeneral_map,cZ2_map,projectInv_map,Z0General_map,pad_map,D0Tape_map,zeta_map,tau_map]
 try rfl
lemma lateYGeneral_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA)(negate:Bool)(r:Nat)(a:Fin (r+4)→PA)(b:Fin (r+2)→PA)(c:Fin r→PA):
 portMap f∘lateYGeneral d raw q G negate r a b c=lateYGeneral (f∘d) (f∘raw) (f q) (portMap f∘G) negate r (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 funext j;change portMap f (lateYGeneral d raw q G negate r a b c j)=_
 unfold lateYGeneral centerY
 rw [center1,scaleZ_map,phase_map,h215_map,lateZGeneral_map];rfl
theorem lateEGeneral_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA)(negate:Bool)(r:Nat)(a:Fin (r+4)→PA)(b:Fin (r+2)→PA)(c:Fin r→PA){l m:Nat}(H:Fin l→PA)(err:Fin m→PA):
 portMap f∘lateEGeneral d raw q G negate r a b c H err=lateEGeneral (f∘d) (f∘raw) (f q) (portMap f∘G) negate r (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘H) (portMap f∘err):=by
 simp only [lateEGeneral,Efinal_map,Ef_map,lateZGeneral_map,stageEZGeneral_map,cD2_map,cY2_map,scaleD_fn,scaleZ_fn,pad_map,D0Tape_map,lateDf_map,lateDD_map,phase_map,h215_map,tau_map,jTape_map,peTape_map]
 try rfl
#print axioms lateYGeneral_map
#print axioms lateEGeneral_map
end AtlasD6SourceCell
