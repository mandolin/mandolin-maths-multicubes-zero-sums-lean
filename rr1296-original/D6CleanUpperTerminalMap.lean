import D6CleanUpperObsMap
namespace AtlasD6UpperTerminalMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6UpperBankMap AtlasD6UpperRowMap AtlasD6UpperObsMap D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
lemma literalMM_map (f:A→+*B)(d:Fin 364→A)(F:Fin 34→PA){w:Nat}(x:Fin 33→PA)(a:Fin (w+1)→PA):
 portMap f∘literalMM d F x a=literalMM (f∘d) (portMap f∘F) (portMap f∘x) (portMap f∘a):=by
 funext k;change portMap f (literalMM d F x a k)=_
 unfold literalMM
 rw [pRem_map,bankTape_fn]
 congr 1
 funext j;exact mulTape_map f d x a j
lemma literalXPow_map (f:A→+*B)(d:Fin 364→A)(F:Fin 34→PA){w:Nat}(a:Fin (w+1)→PA)(n:Nat):
 portMap f∘literalXPow d F a n=literalXPow (f∘d) (portMap f∘F) (portMap f∘a) n:=by
 induction n with
 | zero=>exact shortRead_map f a 33
 | succ n ih=>simp only [literalXPow,literalMM_map,ih]
lemma literalJAt_map (f:A→+*B)(d:Fin 364→A)(F:Fin 34→PA){n:Nat}(hn:n=33)(M:Matrix (Fin n) (Fin n) PA)(p:Fin n→PA){w:Nat}(a:Fin (w+1)→PA)(j:Nat):
 portMap f (literalJAt d F hn M p a j)=literalJAt (f∘d) (portMap f∘F) hn (M.map (portMap f)) (portMap f∘p) (portMap f∘a) j:=by
 unfold literalJAt
 rw [literalJac_map,actualPhiY_map,actualCols_map,shortRead_map]
 -- literalJAt uses an if around ports, not around constants
 have he':portMap f∘(fun i:Fin n=>if i.val=0 then pConst (I:=Fin 364) (1:A) else pConst 0)=(fun i:Fin n=>if i.val=0 then pConst (1:B) else pConst 0):=by
   funext i;by_cases h:i.val=0 <;> simp only [Function.comp_apply,h,if_true,if_false,const_map,map_one,map_zero]
 rw [he']
 congr 1
 funext i;exact congrFun (literalXPow_map f d F a j) (Fin.cast hn i)
lemma sourcePowMap (f:A→+*B)(p:PA)(n:Nat):portMap f (sourcePow p n)=sourcePow (portMap f p) n:=by simp [sourcePow,portMap,map_pow]
lemma literalPD_map (f:A→+*B)(d:Fin 364→A)(h b:PA)(j:Nat→PA)(n:Nat):
 portMap f (literalPD d h b j n)=literalPD (f∘d) (portMap f h) (portMap f b) (portMap f∘j) n:=by
 induction n with
 | zero=>simp [literalPD,const_map]
 | succ n ih=>simp only [literalPD,add_map,mul_map,ih,sourcePowMap,Function.comp_apply]
lemma literalRawK_map (f:A→+*B)(d:Fin 364→A)(F:Fin 34→PA){n:Nat}(hn:n=33)(M:Matrix (Fin n) (Fin n) PA)(p:Fin n→PA){w:Nat}(a:Fin (w+1)→PA)(j:Nat):
 portMap f (literalRawK d F hn M p a j)=literalRawK (f∘d) (portMap f∘F) hn (M.map (portMap f)) (portMap f∘p) (portMap f∘a) j:=by
 unfold literalRawK
 rw [literalPD_map,sourceDot_map,upperAdj_map,shortRead_map]
 have hh:=congrFun (upperAdj_map f d M p) (⟨0,by omega⟩:Fin n)
 change portMap f (upperAdjRow d M p ⟨0,by omega⟩)=_ at hh
 rw [hh]
 congr 1
 funext i;exact literalJAt_map f d F hn M p a i
lemma literalZ_map (f:A→+*B)(H W:PA):portMap f (literalZ H W)=literalZ (portMap f H) (portMap f W):=by simp [literalZ,mul_map,const_map,map_ofNat]
lemma literalE_map (f:A→+*B)(d:Fin 364→A)(H K3 K6 q:PA):
 portMap f (literalE d H K3 K6 q)=literalE (f∘d) (portMap f H) (portMap f K3) (portMap f K6) (portMap f q):=by
 simp only [literalE,pSub_map,mul_map,const_map,map_ofNat,sourcePowMap]
#print axioms literalRawK_map
#print axioms literalE_map
end AtlasD6UpperTerminalMap
