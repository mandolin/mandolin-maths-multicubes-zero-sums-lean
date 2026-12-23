import D6CleanErrorTapeMap
namespace AtlasD6LateEMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6FullBankMap AtlasD6FourMap AtlasD6LateDMap AtlasD6LateYMap AtlasD6ErrorTapeMap D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalComp36 D6PhysicalProjectionCenters D6PhysicalProjectionZ D6LiteralTapes
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma centerZ_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(z:Fin 9→PA)(i:Fin 9):
 (portMap f (centerZ d raw q i (z i)).1,portMap f (centerZ d raw q i (z i)).2)=centerZ (f∘d) (f∘raw) (f q) i ((portMap f∘z) i):=by
 unfold centerZ
 exact center_map f d 230 (z i) q (raw 230) (raw 231) (raw (at230 i))
lemma cZ1_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(z:Fin 9→PA):
 portMap f∘(fun i=>(centerZ d raw q i (z i)).1)=fun i=>(centerZ (f∘d) (f∘raw) (f q) i ((portMap f∘z) i)).1:=by
 funext j;exact congrArg Prod.fst (centerZ_map f d raw q z j)
lemma cZ2_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(z:Fin 9→PA):
 portMap f∘(fun i=>(centerZ d raw q i (z i)).2)=fun i=>(centerZ (f∘d) (f∘raw) (f q) i ((portMap f∘z) i)).2:=by
 funext j;exact congrArg Prod.snd (centerZ_map f d raw q z j)
lemma scaleD_fn (f:A→+*B)(d:Fin 364→A)(e h:PA)(D:Fin 10→PA):
 portMap f∘rescaleD d e h D=rescaleD (f∘d) (portMap f e) (portMap f h) (portMap f∘D):=by funext j;exact scaleD_map f d e h D j
lemma scaleZ_fn (f:A→+*B)(d:Fin 364→A)(e h:PA)(Z:Fin 9→PA):
 portMap f∘rescaleZ d e h Z=rescaleZ (f∘d) (portMap f e) (portMap f h) (portMap f∘Z):=by funext j;exact scaleZ_map f d e h Z j
lemma cD2_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(z:Fin 9→PA):
 portMap f∘(fun i=>(centerD d raw q i (z i)).2)=fun i=>(centerD (f∘d) (f∘raw) (f q) i ((portMap f∘z) i)).2:=by
 funext j;exact congrArg Prod.snd (center_map f d 241 (z j) q (raw 241) (raw 242) (raw (at241 j)))
lemma cY2_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(z:Fin 9→PA):
 portMap f∘(fun i=>(centerY d raw q i (z i)).2)=fun i=>(centerY (f∘d) (f∘raw) (f q) i ((portMap f∘z) i)).2:=by
 funext j;exact congrArg Prod.snd (center_map f d 252 (z j) q (raw 252) (raw 253) (raw (at252 j)))
theorem Ecomplete_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(D0 Df DD:Nat→PA)(d0:Fin 10→PA)(a:Fin 12→PA)(b:Fin 10→PA)(c:Fin 8→PA)
 {l m:Nat}(H:Fin l→PA)(G zeta:Fin 10→PA)(err:Fin m→PA)(t ell eps h j18 j5:PA)(Pe:Fin 7→PA):
 portMap f∘EcompleteTape d raw q D0 Df DD d0 a b c H G zeta err t ell eps h j18 j5 Pe=
 EcompleteTape (f∘d) (f∘raw) (f q) (portMap f∘D0) (portMap f∘Df) (portMap f∘DD) (portMap f∘d0) (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘H) (portMap f∘G) (portMap f∘zeta) (portMap f∘err) (portMap f t) (portMap f ell) (portMap f eps) (portMap f h) (portMap f j18) (portMap f j5) (portMap f∘Pe) := by
 simp only [EcompleteTape,Efinal_map,Ef_map,EZ_map,E0_map,inv2,support_map,List.map_ofFn,projection_map,
   cZ1_map,cZ2_map,cD2_map,cY2_map,projectInv_map,Z0_map,scaleD_fn,scaleZ_fn]
 rfl
lemma jTape_map (f:A→+*B)(d:Fin 364→A)(q:A)(tau:PA)(n:Nat):
 portMap f (jTape d q tau n)=jTape (f∘d) (f q) (portMap f tau) n:=by
 unfold jTape
 rw [mul_map,fold_map,const_map,map_zero,List.map_map]
 simp only [Function.comp_def,pow_map,add_map,mul_map,const_map,map_one]
lemma peTape_map (f:A→+*B)(negate:Bool):
 portMap f∘(peTape negate:Fin 7→PA)=peTape negate:=by
 funext j;fin_cases j <;> cases negate <;> simp [peTape,Function.comp_apply,const_map,map_pow,map_ofNat,map_neg,intPhase]
lemma zeta_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA):
 portMap f∘zeta217Tape d raw q G=zeta217Tape (f∘d) (f∘raw) (f q) (portMap f∘G):=by
 funext j
 unfold zeta217Tape
 simp only [Function.comp_apply]
 split
 · simp [pair217,lowerD0Center,lowerLeadInv,center2,inv1,mul_map,const_map,lead215_map,map_ofNat]
 · rw [neg_map,tau_map]
theorem lateE_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA)(negate:Bool)(a:Fin 12→PA)(b:Fin 10→PA)(c:Fin 8→PA){l m:Nat}(H:Fin l→PA)(err:Fin m→PA):
 portMap f∘lateE d raw q G negate a b c H err=
 lateE (f∘d) (f∘raw) (f q) (portMap f∘G) negate (portMap f∘a) (portMap f∘b) (portMap f∘c) (portMap f∘H) (portMap f∘err):=by
 have pad {n:Nat}(a:Fin n→PA):portMap f∘padded (List.ofFn a)=padded (List.ofFn (portMap f∘a)):=by funext j;rw [Function.comp_apply,padded_map,List.map_ofFn]
 unfold lateE
 rw [Ecomplete_map,pad,pad,pad,D0Tape_map,lateDf_map,lateDD_map,zeta_map,tau_map,phase_map,h215_map,jTape_map,jTape_map,peTape_map]
 simp only [Function.comp_apply,tau_map]
#print axioms Ecomplete_map
#print axioms lateE_map
end AtlasD6LateEMap