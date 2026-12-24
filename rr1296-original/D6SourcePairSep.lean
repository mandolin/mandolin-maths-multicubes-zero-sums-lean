import D6SourceHRead
set_option linter.all false
namespace AtlasD6SourceCell
open GammaActualKxLane GammaActualKxLowSeparation GammaActualKxUnified
variable {K:Type*}[Field K][CharZero K]
theorem pair_equal_by_six_and_ev (a b:Pair K)(u i w u0 i0 q:K)
 (hu:u^3=2)(hi:i^2= -1)(hw:w^3=1)(hw1:w≠1)(hq:q≠0)
 (hc:∀s:Fin 3,∀v:Fin 2,value (u*w^s.val) ((-1:K)^v.val*i) a.c=value (u*w^s.val) ((-1:K)^v.val*i) b.c)
 (he:a.ev u0 i0 q=b.ev u0 i0 q):a=b:=by
 let c:=fun j=>a.c j-b.c j
 have hdiff (x y:K)(h:value x y a.c=value x y b.c):sixVal c x y=0:=by
   rw [←value_is_actual_six]
   simp only [c,sub_eq_add_neg,value_add,value_neg,h,add_neg_cancel]
 have h0:=hdiff u i (by simpa using hc 0 0)
 have h0':=hdiff u (-i) (by simpa using hc 0 1)
 have h1:=hdiff (u*w) i (by simpa using hc 1 0)
 have h1':=hdiff (u*w) (-i) (by simpa using hc 1 1)
 have h2:=hdiff (u*w^2) i (by simpa using hc 2 0)
 have h2':=hdiff (u*w^2) (-i) (by simpa using hc 2 1)
 have hc0:=actual_zero_low_six_from_all_conjugates c u i w hu hi hw hw1 h0 h0' h1 h1' h2 h2'
 have hcc:a.c=b.c:=funext fun j=>sub_eq_zero.mp (hc0 j)
 have herr:a.e=b.e:=by
   unfold Pair.ev at he
   rw [hcc] at he
   exact (mul_left_cancel₀ hq) (add_left_cancel he)
 cases a; cases b
 simp_all
#print axioms pair_equal_by_six_and_ev
end AtlasD6SourceCell