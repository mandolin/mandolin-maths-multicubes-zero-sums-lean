import D6SourceActualNormSame
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial GammaActualKxLane GammaActualKxUnified GammaActualIntegralFixedHandoff GammaActualAllFixedNat
open D6LiteralTapes GammaActualG7G8 GammaActualFixedStartJoined
variable {K:Type*}[Field K][CharZero K]
lemma cubPair_low (u i:K)(a b c:Int):value u i (cubPair a b c).c=(a:K)+(b:K)*u+(c:K)*u^2:=by
 norm_num [value,cubPair,mon,Fin.sum_univ_succ,Fin.succ]
 ring
lemma cubPair_ev (u i q:K)(a b c:Int):(cubPair a b c).ev u i q=(a:K)+(b:K)*u+(c:K)*u^2:=by
 rw [Pair.ev,cubPair_low]
 simp [cubPair]
theorem pairHfinal_poly (f:Pair K→K)(u i:K)(hs:∀x,f (scalarPair x)=x)
 (hc:∀a b c:Int,f (cubPair a b c)=(a:K)+(b:K)*u+(c:K)*u^2):
 pairEvalPoly f (pairHfinal (K:=K))=prodH D6PhysicalTag1.tag1 u i:=by
 have H:pairHfinal (K:=K)=List.ofFn (![cubPair 0 0 32,cubPair (-32) (-32) (-48),cubPair 64 48 32,cubPair (-40) (-32) (-20),cubPair 12 12 10,cubPair (-4) (-2) (-2),scalarPair 1]) :=rfl
 rw [H,pairEvalPoly_ofFn f (hs 0)]
 unfold polyOf prodH D6PhysicalTag1.tag1 D
 norm_num [flag,Tag.l,Tag.d,GammaActualFixedStartJoined.labell,GammaActualFixedStartJoined.labelh,GammaActualFixedStartJoined.labelD,GammaFixedSupportCoprime.g9,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ,hs,hc,reflectX_C,reflectX_X,map_add,map_mul,map_pow,map_one,map_ofNat]
 ring
theorem tag1H_prod (u i:K):D6PhysicalTag1.tag1.H u i=prodH D6PhysicalTag1.tag1 u i:=by
 unfold D6PhysicalTag1.tag1 Tag.H prodH GammaActualFixedStartJoined.actualH
 norm_num [flag,Tag.l,Tag.d,GammaActualFixedStartJoined.labell,GammaActualFixedStartJoined.labelh,GammaActualFixedStartJoined.labelD,GammaFixedSupportCoprime.Dr,GammaFixedSupportCoprime.D,GammaActualG7G8.D,GammaActualG7G8.reflectX,GammaFixedSupportCoprime.g9]
 left
 ring
theorem pairH0_sameExpr (u i q eu ei s t w:K)(hu:u^3=2+q*eu)(hi:i^2= -1+q*ei)
 (hs:s^3=2)(ht:t^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:q≠0)(k:Nat):
 pairAt (pairH0 u i q eu ei) k=(hExpr D6PhysicalTag1.tag1 k).replay u i q eu ei:=by
 rw [pairH0_exact]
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
   change value x y (pairAt pairHfinal k).c=value x y ((hExpr D6PhysicalTag1.tag1 k).replay u i q eu ei).c
   rw [pairAt_coeff (fun p=>value x y p.c) (scalarPair_low x y 0),pairHfinal_poly _ x y (scalarPair_low x y) (cubPair_low x y),actual_all_replayed_low u i q eu ei x y hx hy]
   rw [←tag1H_prod x y]
   exact ((eval_h_actual D6PhysicalTag1.tag1 x y q).2 hy k).symm
 · rw [pairAt_coeff (fun p=>p.ev u i q) (scalarPair_ev u i q 0),pairHfinal_poly _ u i (scalarPair_ev u i q) (cubPair_ev u i q),actual_all_replayed_at_q u i q eu ei hu hi]
   exact ((eval_h_actual D6PhysicalTag1.tag1 u i q).1 k).symm
#print axioms pairH0_sameExpr
end AtlasD6SourceCell