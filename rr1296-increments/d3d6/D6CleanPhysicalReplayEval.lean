import D6CleanStartupErrorPorts
namespace AtlasD6PhysicalReplayEval
open GammaActualKxLane GammaActualFixedNorExpr
variable {K:Type*}[Field K][CharZero K]
theorem replay_eval (u i q eu ei:K)(hU:u^3=2+q*eu)(hI:i^2= -1+q*ei)(x:Expr K):
 ((x.replay u i q eu ei).ev u i q)=x.eval (fun t=>t.ev u i q) := by
 induction x with
 | lit a=>rfl
 | plus a b ha hb=>
   simp only [Expr.replay,Expr.eval,←ha,←hb]
   simp only [Pair.ev,plus,value_add]
   ring
 | neg a ha=>
   simp only [Expr.replay,Expr.eval,←ha]
   simp only [Pair.ev,neg,value_neg]
   ring
 | times a b ha hb=>
   simp only [Expr.replay,Expr.eval,←ha,←hb]
   rw [actual_times_pair _ _ _ _ _ hU hI]
#print axioms replay_eval
end AtlasD6PhysicalReplayEval