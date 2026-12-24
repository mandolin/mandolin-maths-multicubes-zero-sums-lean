import D6CleanFinalNormalMap
namespace AtlasD6LateDMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6FullBankMap AtlasD6FourMap D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalComp36 D6PhysicalProjectionCenters D6LiteralTapes
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma ht_map (f:A→+*B)(e:PA):portMap f∘htTape e=htTape (portMap f e):=by
 funext j;fin_cases j
 · change portMap f (pMul (pConst 2) e)=pMul (pConst 2) (portMap f e);rw [mul_map,const_map,map_ofNat]
 · exact (const_map f (36:A)).trans (congrArg pConst (map_ofNat f 36))
lemma cpStep_map (f:A→+*B)(d:Fin 364→A)(e v:PA){n:Nat}(y:Fin n→PA):
 portMap f∘cpStep d e v y=cpStep (f∘d) (portMap f e) (portMap f v) (portMap f∘y):=by
 funext k
 unfold cpStep
 simp only [Function.comp_apply]
 split <;> simp only [add_map,mulTape_map,ht_map]
lemma cp_map (f:A→+*B)(d:Fin 364→A)(e:PA)(n:Nat)(a:Fin (n+1)→PA):
 portMap f∘cpTape d e n a=cpTape (f∘d) (portMap f e) n (portMap f∘a):=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   rw [cpTape,cpTape,cpStep_map,ih]
   rfl
lemma scaleD_map (f:A→+*B)(d:Fin 364→A)(e h:PA)(D:Fin 10→PA)(k:Fin 9):
 portMap f (rescaleD d e h D k)=rescaleD (f∘d) (portMap f e) (portMap f h) (portMap f∘D) k := by
 unfold rescaleD
 rw [mul_map,pow_map]
 exact congrArg (pMul (pPow (portMap f h) 18)) (congrFun (cp_map f d e 9 D) _)
lemma scaleZ_map (f:A→+*B)(d:Fin 364→A)(e h:PA)(Z:Fin 9→PA)(k:Fin 9):
 portMap f (rescaleZ d e h Z k)=rescaleZ (f∘d) (portMap f e) (portMap f h) (portMap f∘Z) k := by
 unfold rescaleZ
 rw [mul_map,mul_map,pow_map,const_map,map_ofNat]
 exact congrArg (pMul (pMul (pConst 81) (pPow (portMap f h) 5))) (congrFun (cp_map f d e 8 Z) k)
lemma h215_map (f:A→+*B)(d raw:Fin 364→A)(G:Fin 10→PA):
 portMap f (h215Tape d raw G)=h215Tape (f∘d) (f∘raw) (portMap f∘G):=by
 simp [h215Tape,lowerLeadInv,mul_map,inv1,lead215_map]
lemma tau_map (f:A→+*B)(d raw:Fin 364→A)(G:Fin 10→PA):
 portMap f (tau215 d raw G)=tau215 (f∘d) (f∘raw) (portMap f∘G):=by
 simp [tau215,lowerLeadInv,inv2,lead215_map]
lemma phase_map (f:A→+*B)(b:Bool):portMap f (phasePort b:PA)=phasePort b:=by
 simp [phasePort,const_map]
lemma monic9_map (f:A→+*B)(D:Fin 9→PA):
 portMap f∘monic9Tape D=monic9Tape (portMap f∘D):=by
 funext k;unfold monic9Tape; simp only [Function.comp_apply];split <;> simp [const_map]
lemma lateDf_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA)(negate:Bool):
 portMap f∘lateDf d raw q G negate=lateDf (f∘d) (f∘raw) (f q) (portMap f∘G) negate:=by
 unfold lateDf
 rw [monic9_map]
 congr 1
 funext k
 rw [Function.comp_apply,scaleD_map,phase_map,h215_map,D0Tape_map]
theorem lateDD_map (f:A→+*B)(d raw:Fin 364→A)(q:A)(G:Fin 10→PA)(negate:Bool):
 portMap f∘lateDD d raw q G negate=lateDD (f∘d) (f∘raw) (f q) (portMap f∘G) negate:=by
 unfold lateDD
 rw [monic9_map]
 congr 1
 funext k
 simp only [Function.comp_apply,centerD,center1,scaleD_map,phase_map,h215_map,D0Tape_map]
#print axioms lateDD_map
end AtlasD6LateDMap