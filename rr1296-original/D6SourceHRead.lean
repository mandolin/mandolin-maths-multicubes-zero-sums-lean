import D6SourceH
import D6SourceKxOrder
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts GammaActualKxLane
variable {K:Type*}[Field K][CharZero K]
lemma cubPair_add (a b c e f g:Int):plus (cubPair (K:=K) a b c) (cubPair e f g)=cubPair (a+e) (b+f) (c+g):=by
 unfold plus cubPair
 congr 1
 · funext j
   fin_cases j <;> simp
 · simp
lemma cubPair_scale (u i q eu ei:K)(a b c t:Int):
 times u i q eu ei (cubPair a b c) (scalarPair (t:K))=cubPair (a*t) (b*t) (c*t):=by
 rw [scalarPair_times]
 unfold cubPair
 congr 1
 · funext j
   fin_cases j <;> simp
 · simp
lemma scalarPair_zero_plus (x:Pair K):plus (scalarPair 0) x=x:=by
 cases x
 simp [plus,scalarPair]
lemma scalarOne_times (u i q eu ei:K)(x:Pair K):times u i q eu ei (scalarPair 1) x=x:=by
 rw [pairTimes_swap,scalarPair_times]
 cases x;simp
lemma scalarPair_cast_times (u i q eu ei:K)(a b:Int):times u i q eu ei (scalarPair (a:K)) (scalarPair (b:K))=scalarPair ((a*b:Int):K):=by
 rw [←scalarPair_mul]
 simp
lemma scalarLeft_cubMul (u i q eu ei:K)(a b c t:Int):times u i q eu ei (scalarPair (t:K)) (cubPair a b c)=cubPair (a*t) (b*t) (c*t):=by rw [pairTimes_swap,cubPair_scale]
lemma cubPair_addScalar (a b c t:Int):plus (cubPair (K:=K) a b c) (scalarPair (t:K))=cubPair (a+t) b c:=by
 rw [←cubPair_scalar,cubPair_add]
 simp
lemma scalar_addCubPair (a b c t:Int):plus (scalarPair (t:K)) (cubPair a b c)=cubPair (a+t) b c:=by
 rw [pairPlus_swap,cubPair_addScalar]
lemma cubPair_times_negTwo (u i q eu ei:K)(a b c:Int):
 times u i q eu ei (cubPair a b c) (scalarPair (-2:K))=cubPair (a*(-2)) (b*(-2)) (c*(-2)):=by
 simpa using cubPair_scale u i q eu ei a b c (-2)
lemma pairOne_right (u i q eu ei:K)(x:Pair K):times u i q eu ei x (scalarPair 1)=x:=by
 rw [pairTimes_swap,scalarOne_times]
lemma cubPair_add_negTwo (a b c:Int):plus (cubPair (K:=K) a b c) (scalarPair (-2:K))=cubPair (a+(-2)) b c:=by
 simpa using cubPair_addScalar (K:=K) a b c (-2)
lemma pairH8_init (u i q eu ei:K):pairPolyMul u i q eu ei [scalarPair 1] pairH8=pairH8:=by
 simp [pairPolyMul,pairH8,polyIndexPairs,pairAt,List.range_succ,scalarPair_zero_plus,scalarOne_times]
def pairHstep1 :List (Pair K):=[cubPair 0 0 (-16),cubPair 16 16 16,cubPair (-24) (-16) (-8),cubPair 8 8 6,cubPair (-2) (-2) (-2),scalarPair 1]
def pairHfinal :List (Pair K):=[cubPair 0 0 32,cubPair (-32) (-32) (-48),cubPair 64 48 32,cubPair (-40) (-32) (-20),cubPair 12 12 10,cubPair (-4) (-2) (-2),scalarPair 1]
lemma pairHstep1_eq (u i q eu ei:K):pairPolyMul u i q eu ei pairH8 pairH9=pairHstep1:=by
 norm_num [pairPolyMul,pairH8,pairH9,pairHstep1,polyIndexPairs,pairAt,List.range_succ,scalarPair_zero_plus,cubPair_add,cubPair_scale,scalarPair_cast_times,scalarLeft_cubMul,cubPair_addScalar,scalar_addCubPair,cubPair_times_negTwo,pairOne_right,scalarOne_times,cubPair_add_negTwo]
lemma pairHstep2_eq (u i q eu ei:K):pairPolyMul u i q eu ei pairHstep1 pairH9=pairHfinal:=by
 norm_num [pairPolyMul,pairHstep1,pairH9,pairHfinal,polyIndexPairs,pairAt,List.range_succ,scalarPair_zero_plus,cubPair_add,cubPair_scale,scalarPair_cast_times,scalarLeft_cubMul,cubPair_addScalar,scalar_addCubPair,cubPair_times_negTwo,pairOne_right,scalarOne_times,cubPair_add_negTwo]
theorem pairH0_exact (u i q eu ei:K):pairH0 u i q eu ei=pairHfinal:=by
 rw [pairH0,pairH8_init,pairHstep1_eq,pairHstep2_eq]
#print axioms pairH0_exact
end AtlasD6SourceCell