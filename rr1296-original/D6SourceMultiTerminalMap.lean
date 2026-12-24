import D6SourceMultiObsMap
import D6SourceMultiTapeMap
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6UpperBankMap AtlasD6UpperRowMap AtlasD6UpperObsMap D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT Matrix
variable {I A B:Type*}[Fintype I][DecidableEq I][CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (I) A
lemma genericMM_map (f:A→+*B)(d:I→A)(F:Fin 34→PA){w:Nat}(x:Fin 33→PA)(a:Fin (w+1)→PA):
 portMap f∘genericMM d F x a=genericMM (f∘d) (portMap f∘F) (portMap f∘x) (portMap f∘a):=by
 funext k;change portMap f (genericMM d F x a k)=_
 unfold genericMM
 rw [genericPRem_map,genericBankTape_fn]
 congr 1
 funext j;exact genericMulTape_map f d x a j
lemma genericXPow_map (f:A→+*B)(d:I→A)(F:Fin 34→PA){w:Nat}(a:Fin (w+1)→PA)(n:Nat):
 portMap f∘genericXPow d F a n=genericXPow (f∘d) (portMap f∘F) (portMap f∘a) n:=by
 induction n with
 | zero=>exact genericShortRead_map f a 33
 | succ n ih=>simp only [genericXPow,genericMM_map,ih]
lemma genericJAt_map (f:A→+*B)(d:I→A)(F:Fin 34→PA){n:Nat}(hn:n=33)(M:Matrix (Fin n) (Fin n) PA)(p:Fin n→PA){w:Nat}(a:Fin (w+1)→PA)(j:Nat):
 portMap f (genericJAt d F hn M p a j)=genericJAt (f∘d) (portMap f∘F) hn (M.map (portMap f)) (portMap f∘p) (portMap f∘a) j:=by
 unfold genericJAt
 rw [genericJac_map,genericPhiY_map,genericCols_map,genericShortRead_map]
 -- genericJAt uses an if around ports, not around constants
 have he':portMap f∘(fun i:Fin n=>if i.val=0 then pConst (I:=I) (1:A) else pConst 0)=(fun i:Fin n=>if i.val=0 then pConst (1:B) else pConst 0):=by
   funext i;by_cases h:i.val=0 <;> simp only [Function.comp_apply,h,if_true,if_false,const_map,map_one,map_zero]
 rw [he']
 congr 1
 funext i;exact congrFun (genericXPow_map f d F a j) (Fin.cast hn i)
lemma genericPowMap (f:A→+*B)(p:PA)(n:Nat):portMap f (sourcePow p n)=sourcePow (portMap f p) n:=by simp [sourcePow,portMap,map_pow]
lemma genericPD_map (f:A→+*B)(d:I→A)(h b:PA)(j:Nat→PA)(n:Nat):
 portMap f (literalPD d h b j n)=literalPD (f∘d) (portMap f h) (portMap f b) (portMap f∘j) n:=by
 induction n with
 | zero=>simp [literalPD,const_map]
 | succ n ih=>simp only [literalPD,add_map,mul_map,ih,genericPowMap,Function.comp_apply]
lemma genericRawK_map (f:A→+*B)(d:I→A)(F:Fin 34→PA){n:Nat}(hn:n=33)(M:Matrix (Fin n) (Fin n) PA)(p:Fin n→PA){w:Nat}(a:Fin (w+1)→PA)(j:Nat):
 portMap f (genericRawK d F hn M p a j)=genericRawK (f∘d) (portMap f∘F) hn (M.map (portMap f)) (portMap f∘p) (portMap f∘a) j:=by
 unfold genericRawK
 rw [genericPD_map,genericDot_map,genericUpperAdj_map,genericShortRead_map]
 have hh:=congrFun (genericUpperAdj_map f d M p) (⟨0,by omega⟩:Fin n)
 change portMap f (upperAdjRow d M p ⟨0,by omega⟩)=_ at hh
 rw [hh]
 congr 1
 funext i;exact genericJAt_map f d F hn M p a i
lemma genericZ_map (f:A→+*B)(H W:PA):portMap f (literalZ H W)=literalZ (portMap f H) (portMap f W):=by simp [literalZ,mul_map,const_map,map_ofNat]
lemma genericE_map (f:A→+*B)(d:I→A)(H K3 K6 q:PA):
 portMap f (literalE d H K3 K6 q)=literalE (f∘d) (portMap f H) (portMap f K3) (portMap f K6) (portMap f q):=by
 simp only [literalE,genericPSub_map,mul_map,const_map,map_ofNat,genericPowMap]
#print axioms genericRawK_map
#print axioms genericE_map
end AtlasD6SourceMultiCRT

