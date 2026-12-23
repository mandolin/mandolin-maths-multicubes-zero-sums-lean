import D6CleanLateDMap
namespace AtlasD6LateYMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6FullBankMap AtlasD6FourMap AtlasD6LateDMap D6FormalActualPorts D6LiteralAdjMV D6PhysicalActualELiteral D6PhysicalComp36 D6PhysicalProjectionCenters D6PhysicalProjectionZ D6LiteralTapes D6ActualMovingTwo Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma supportAdj_map (f:A→+*B)(d:Fin 364→A)(n:Nat)(D:Nat→PA)(H:List PA)(k:Fin (n+1)):
 portMap f ((actualSupportD d n D H).2 k)=(actualSupportD (f∘d) n (portMap f∘D) (H.map (portMap f))).2 k := by
 have hm:(actualColsMatrix d n D H).map (portMap f)=actualColsMatrix (f∘d) n (portMap f∘D) (H.map (portMap f)):=by
   ext r c
   change portMap f (physicalCols d (fun i:Fin (n+1)=>D i.val) (initialRemainder d (n+1) D H) c.val r)=_
   rw [cols_map]
   congr 1
   funext i;exact initial_map f d _ D H i
 unfold actualSupportD
 rw [adjport_map,hm]
 have he:portMap f∘(fun i:Fin (n+1)=>pConst (I:=Fin 364) (if i.val=0 then (1:A) else 0))=(fun i:Fin (n+1)=>pConst (if i.val=0 then (1:B) else 0)):=by
   funext i;by_cases h:i=0 <;> simp [h,Function.comp_apply,const_map]
 rw [he]
lemma pole_map (f:A→+*B):portMap f∘(poleP:Fin 7→PA)=(poleP:Fin 7→Port (Fin 364) B) := by
 funext j;fin_cases j <;> simp [poleP,Function.comp_apply,const_map,map_ofNat,map_neg]
lemma BTape_map (f:A→+*B)(d:Fin 364→A)(a:Fin 12→PA)(b:Fin 10→PA)(c:Fin 8→PA):
 portMap f∘BTape d a b c=BTape (f∘d) (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 funext k
 change portMap f (BTape d a b c k)=_
 unfold BTape
 rw [add_map,neg_map,mulTape_map,mulTape_map,pole_map]
 congr 3
 funext j
 exact mulTape_map f d c c j.val
lemma projectInv_map (f:A→+*B)(d raw:Fin 364→A)(D:Nat→PA)(R:List PA):
 portMap f∘projectInvTape d raw D R=projectInvTape (f∘d) (f∘raw) (portMap f∘D) (R.map (portMap f)) := by
 funext k;change portMap f (projectInvTape d raw D R k)=_
 unfold projectInvTape
 rw [mul_map,inv1,support_map,supportAdj_map];rfl
lemma Z0_map (f:A→+*B)(d raw:Fin 364→A)(D:Nat→PA)(R:List PA)(a:Fin 12→PA)(b:Fin 10→PA)(c:Fin 8→PA):
 portMap f∘Z0Tape d raw D R a b c=Z0Tape (f∘d) (f∘raw) (portMap f∘D) (R.map (portMap f)) (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 funext k;change portMap f (Z0Tape d raw D R a b c k)=_
 unfold Z0Tape
 rw [initial_map,List.map_ofFn]
 congr 1
 apply congrArg List.ofFn
 funext j
 rw [Function.comp_apply,mulTape_map,BTape_map,projectInv_map]
lemma ZTape_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(D:Nat→PA)(R:List PA)(a:Fin 12→PA)(b:Fin 10→PA)(c:Fin 8→PA)(k:Fin 9):
 portMap f (ZTape d raw q D R a b c k).1=(ZTape (f∘d) (f∘raw) (f q) (portMap f∘D) (R.map (portMap f)) (portMap f∘a) (portMap f∘b) (portMap f∘c) k).1 := by
 unfold ZTape centerZ
 rw [center1]
 exact congrArg (fun p=>(physCenter (f∘d) 230 p (f q) (f (raw 230)) (f (raw 231)) (f (raw (at230 k)))).1) (congrFun (Z0_map f d raw D R a b c) k)
lemma lateZ_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA)(a:Fin 12→PA)(b:Fin 10→PA)(c:Fin 8→PA):
 portMap f∘lateZ d raw q G a b c=lateZ (f∘d) (f∘raw) (f q) (portMap f∘G) (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 funext k;change portMap f (lateZ d raw q G a b c k)=_
 unfold lateZ
 rw [ZTape_map,List.map_ofFn,projection_map]
 have hp:portMap f∘padded (List.ofFn (D0Tape d raw q G))=padded (List.ofFn (D0Tape (f∘d) (f∘raw) (f q) (portMap f∘G))) := by
   funext j;rw [Function.comp_apply,padded_map,List.map_ofFn,D0Tape_map]
 rw [hp]
theorem lateY_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA)(negate:Bool)(a:Fin 12→PA)(b:Fin 10→PA)(c:Fin 8→PA):
 portMap f∘lateY d raw q G negate a b c=lateY (f∘d) (f∘raw) (f q) (portMap f∘G) negate (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 funext j;change portMap f (lateY d raw q G negate a b c j)=_
 unfold lateY centerY
 rw [center1,scaleZ_map,phase_map,h215_map,lateZ_map];rfl
#print axioms lateY_map
end AtlasD6LateYMap