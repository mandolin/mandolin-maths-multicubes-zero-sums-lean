import D6CleanFourABCLocality
namespace AtlasD6KxLocality
open AtlasD6PortLocality AtlasD6BasisLocality AtlasD6FoldHLocality D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1FixedDV
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
local notation "KP" => PhysicalKx (Fin 364) A
def KLocal (S:Fin 364→Prop)(x:(Fin 364→A)→KP):Prop :=
 (∀j,Local S (fun d=>(x d).c j)) ∧ Local S (fun d=>(x d).e)
lemma pow_local' {S:Fin 364→Prop}(x:(Fin 364→A)→PT)(hx:Local S x)(n:Nat):
 Local S (fun d=>sourcePow (x d) n) := by
 refine ⟨?_,fun d e h=>congrArg (fun a=>sourcePow a n) (hx.2 d e h)⟩
 intro d i hi
 simp [sourcePow,hx.1 d i hi]
lemma kcub_local {S:Fin 364→Prop}(a b:(Fin 364→A)→Fin 3→PT)
 (ha:∀j,Local S (fun d=>a d j))(hb:∀j,Local S (fun d=>b d j))(k:Fin 3):
 Local S (fun d=>kcub d (a d) (b d) k) := by
 fin_cases k
 · exact add_local (mul_local (ha 0) (hb 0)) (mul_local (const_local S 2) (add_local (mul_local (ha 1) (hb 2)) (mul_local (ha 2) (hb 1))))
 · exact add_local (add_local (mul_local (ha 0) (hb 1)) (mul_local (ha 1) (hb 0))) (mul_local (mul_local (const_local S 2) (ha 2)) (hb 2))
 · exact add_local (add_local (mul_local (ha 0) (hb 2)) (mul_local (ha 1) (hb 1))) (mul_local (ha 2) (hb 0))
lemma lowmul_local {S:Fin 364→Prop}(a b:(Fin 364→A)→Fin 6→PT)
 (ha:∀j,Local S (fun d=>a d j))(hb:∀j,Local S (fun d=>b d j))(k:Fin 6):
 Local S (fun d=>kxLowMul d (a d) (b d) k) := by
 unfold kxLowMul
 split
 · exact add_local (kcub_local _ _ (fun _=>ha _) (fun _=>hb _) _) (neg_local (kcub_local _ _ (fun _=>ha _) (fun _=>hb _) _))
 · exact add_local (kcub_local _ _ (fun _=>ha _) (fun _=>hb _) _) (kcub_local _ _ (fun _=>ha _) (fun _=>hb _) _)
lemma kxlow_local {S:Fin 364→Prop}(u i:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(a:(Fin 364→A)→KP)(ha:KLocal S a):
 Local S (fun d=>kxLow d (u d) (i d) (a d)) := by
 unfold kxLow sourceDot
 apply ofFn_fold_local
 intro j
 apply mul_local (ha.1 j)
 fin_cases j
 · exact const_local S 1
 · exact hu
 · exact mul_local hu hu
 · exact hi
 · exact mul_local hi hu
 · exact mul_local (mul_local hi hu) hu
lemma kxval_local {S:Fin 364→Prop}(u i q:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(hq:Local S q)
 (a:(Fin 364→A)→KP)(ha:KLocal S a):
 Local S (fun d=>kxVal d (u d) (i d) (q d) (a d)) :=
 add_local (kxlow_local u i hu hi a ha) (mul_local hq ha.2)
lemma errorcell_local {S:Fin 364→Prop}(u i eu ei:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(heu:Local S eu)(hei:Local S ei)(U J:Nat):
 Local S (fun d=>kxErrorCell d (u d) (i d) (eu d) (ei d) U J) := by
 by_cases hU:U≥3 <;> by_cases hJ:J≥2
 · simp only [kxErrorCell,hU,hJ,if_true,true_or]
   exact mul_local (add_local (mul_local heu (pow_local' i hi J)) (mul_local hei (const_local S 2))) (pow_local' u hu (U%3))
 · simp only [kxErrorCell,hU,hJ,if_true,if_false,true_or]
   exact mul_local (mul_local heu (pow_local' i hi J)) (pow_local' u hu (U%3))
 · simp only [kxErrorCell,hU,hJ,if_false,if_true,false_or]
   exact mul_local (add_local (const_local S 0) (mul_local hei (const_local S 1))) (pow_local' u hu (U%3))
 · simp only [kxErrorCell,hU,hJ,if_false,false_or]
   exact const_local S 0
lemma errprod_local {S:Fin 364→Prop}(u i q eu ei:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(hq:Local S q)(heu:Local S eu)(hei:Local S ei)
 (x y:(Fin 364→A)→KP)(hx:KLocal S x)(hy:KLocal S y):
 Local S (fun d=>kxErrorProduct d (u d) (i d) (q d) (eu d) (ei d) (x d) (y d)) := by
 let L:List (Fin 6×Fin 6):=(List.ofFn (fun a:Fin 6=>List.ofFn (fun b:Fin 6=>(a,b)))).flatten
 let f:Fin 6×Fin 6→(Fin 364→A)→PT:=fun ab d=>if 3≤ab.1.val%3+ab.2.val%3 ∨ 2≤ab.1.val/3+ab.2.val/3 then
   pMul (pMul ((x d).c ab.1) ((y d).c ab.2)) (kxErrorCell d (u d) (i d) (eu d) (ei d) (ab.1.val%3+ab.2.val%3) (ab.1.val/3+ab.2.val/3)) else pConst 0
 have hf:∀ab,Local S (f ab):=by
   intro ab;unfold f;split
   · exact mul_local (mul_local (hx.1 _) (hy.1 _)) (errorcell_local u i eu ei hu hi heu hei _ _)
   · exact const_local S 0
 let h:=fun d=>pAdd d (pMul (x d).e (kxVal d (u d) (i d) (q d) (y d))) (pMul (kxLow d (u d) (i d) (x d)) (y d).e)
 have hh:Local S h:=add_local (mul_local hx.2 (kxval_local u i q hu hi hq y hy)) (mul_local (kxlow_local u i hu hi x hx) hy.2)
 have he:(fun d=>kxErrorProduct d (u d) (i d) (q d) (eu d) (ei d) (x d) (y d))=(fun d=>(L.map (fun ab=>f ab d)).foldl (pAdd d) (h d)):=by
   funext d;simp [kxErrorProduct,kxErrorList,L,List.map_flatten,List.map_ofFn,f,h,Function.comp_def]
 rw [he]
 exact fold_map_local L f hf h hh
theorem kxmul_local {S:Fin 364→Prop}(u i q eu ei:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(hq:Local S q)(heu:Local S eu)(hei:Local S ei)
 (x y:(Fin 364→A)→KP)(hx:KLocal S x)(hy:KLocal S y):
 KLocal S (fun d=>kxMul d (u d) (i d) (q d) (eu d) (ei d) (x d) (y d)) :=
 ⟨lowmul_local _ _ hx.1 hy.1,errprod_local u i q eu ei hu hi hq heu hei x y hx hy⟩
lemma kxsub_local {S:Fin 364→Prop}(x y:(Fin 364→A)→KP)(hx:KLocal S x)(hy:KLocal S y):
 KLocal S (fun d=>kxSub d (x d) (y d)) :=
 ⟨fun j=>add_local (hx.1 j) (neg_local (hy.1 j)),add_local hx.2 (neg_local hy.2)⟩
#print axioms kxmul_local
#print axioms kxsub_local
end AtlasD6KxLocality