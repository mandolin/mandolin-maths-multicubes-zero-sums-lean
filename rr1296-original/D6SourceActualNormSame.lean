import D6SourceActualNorm
import D6SourcePairSep
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6LiteralTapes GammaActualKxLane GammaActualKxUnified GammaActualFixedBasis GammaActualIntegralFixedHandoff
open GammaActualFixedNorExpr GammaActualFixedCorporate GammaIntegralJetRows
open D6Tag1ActualBasis
variable {K:Type*}[Field K][CharZero K]
lemma scalarPair_low (s t a:K):value s t (scalarPair a).c=a:=by
 norm_num [value,scalarPair,mon,Fin.sum_univ_succ,Fin.succ]
lemma scalarPair_ev (s t q a:K):(scalarPair a).ev s t q=a:=by
 rw [Pair.ev,scalarPair_low]
 simp [scalarPair]
lemma initialPair_low (s t:K)(a:Fin 24→K)(r:Fin 30):value s t (initialPair a r).c=fixedStart s t sourceBasis a r:=rfl
lemma initialPair_ev (s t q:K)(a:Fin 24→K)(r:Fin 30):(initialPair a r).ev s t q=fixedStart s t sourceBasis a r:=by
 simp [Pair.ev,initialPair, fixedStart]
theorem pairNorm0_poly (u i q eu ei:K)(f:Pair K→K)(hs:∀x,f (scalarPair x)=x)
 (hadd:∀x y,f (plus x y)=f x+f y)(hneg:∀x,f (GammaActualKxLane.neg x)= -f x)(hmul:∀x y,f (times u i q eu ei x y)=f x*f y)(a:Fin 24→K):
 pairEvalPoly f (pairNorm0 u i q eu ei a)=normP D6Tag1G8.ab (fun r=>f (initialPair a r)):=by
 unfold pairNorm0
 rw [pairEvalPoly_nor u i q eu ei f (hs 0) (hs 3) hadd hneg hmul,pairEvalPoly_pack0 f (hs 0),pairEvalPoly_pack1 f (hs 0),pairEvalPoly_pack2 f (hs 0),pairEvalPoly_scalarP f hs]
 unfold normP GammaFixedActualG2.sourceNorm
 ring
theorem pairNorm0_evPoly (u i q eu ei:K)(hu:u^3=2+q*eu)(hi:i^2= -1+q*ei)(a:Fin 24→K):
 pairEvalPoly (fun p=>p.ev u i q) (pairNorm0 u i q eu ei a)=normP D6Tag1G8.ab (fixedStart u i sourceBasis a):=by
 rw [pairNorm0_poly u i q eu ei (fun p=>p.ev u i q) (scalarPair_ev u i q)]
 · congr 1
   funext r
   exact initialPair_ev u i q a r
 · intro x y
   simp only [Pair.ev,plus,value_add]
   ring
 · intro x
   simp only [Pair.ev,GammaActualKxLane.neg,value_neg]
   ring
 · exact actual_times_pair u i q eu ei hu hi
theorem pairNorm0_lowPoly (u i q eu ei s t:K)(hs:s^3=2)(ht:t^2= -1)(a:Fin 24→K):
 pairEvalPoly (fun p=>value s t p.c) (pairNorm0 u i q eu ei a)=normP D6Tag1G8.ab (fixedStart s t sourceBasis a):=by
 rw [pairNorm0_poly u i q eu ei (fun p=>value s t p.c) (scalarPair_low s t)]
 · rfl
 · intro x y
   exact value_add s t x.c y.c
 · intro x
   exact value_neg s t x.c
 · intro x y
   exact actual_raw_low_embedding s t hs ht x.c y.c
theorem pairNorm0_sameExpr (u i q eu ei s t w:K)(hu:u^3=2+q*eu)(hi:i^2= -1+q*ei)
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:q≠0)(a:Fin 24→K)(k:Nat):
 pairAt (pairNorm0 u i q eu ei a) k=(nExpr D6Tag1G8.ab sourceBasis a k).replay u i q eu ei:=by
 apply pair_equal_by_six_and_ev _ _ s t w u i q hs ht hw hw1 hq
 · intro j l
   let x:=s*w^j.val
   let y:=(-1:K)^l.val*t
   have hx:x^3=2:=by
     dsimp [x]
     rw [mul_pow,hs,←pow_mul,Nat.mul_comm j.val 3,pow_mul,hw,one_pow,mul_one]
   have hy:y^2= -1:=by
     dsimp [y]
     rw [mul_pow,ht,←pow_mul,Nat.mul_comm l.val 2,pow_mul]
     norm_num
   change value x y (pairAt (pairNorm0 u i q eu ei a) k).c=value x y ((nExpr D6Tag1G8.ab sourceBasis a k).replay u i q eu ei).c
   rw [pairAt_coeff (fun p=>value x y p.c) (scalarPair_low x y 0),pairNorm0_lowPoly u i q eu ei x y hx hy a,actual_all_replayed_low u i q eu ei x y hx hy]
   exact ((eval_norm_actual D6Tag1G8.ab sourceBasis a x y q).2 k).symm
 · rw [pairAt_coeff (fun p=>p.ev u i q) (scalarPair_ev u i q 0),pairNorm0_evPoly u i q eu ei hu hi a,actual_all_replayed_at_q u i q eu ei hu hi]
   exact ((eval_norm_actual D6Tag1G8.ab sourceBasis a u i q).1 k).symm
#print axioms pairNorm0_sameExpr
end AtlasD6SourceCell