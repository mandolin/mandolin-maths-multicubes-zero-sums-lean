import D6SourceNor
import D6LiteralH0Tapes
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial GammaActualKxLane D6LiteralTapes
variable {K:Type*}[Field K][CharZero K]
lemma range_eq_ofFn (n:Nat):List.range n=List.ofFn (fun j:Fin n=>j.val):=by
 apply List.ext_getElem
 · simp
 · intros; simp
lemma listSum_filter_map {T:Type*}(p:T→Bool)(f:T→K)(L:List T):
 ((L.filter p).map f).sum=(L.map fun x=>if p x then f x else 0).sum:=by
 induction L with
 | nil=>rfl
 | cons a L ih=>cases h:p a <;> simp [h,ih]
lemma listSum_flatMap_map {T U:Type*}(f:T→List U)(g:U→K)(L:List T):
 ((L.flatMap f).map g).sum=(L.map fun x=>((f x).map g).sum).sum:=by
 induction L with
 | nil=>rfl
 | cons a L ih=>simp [List.flatMap_cons,List.map_append,List.sum_append,ih]
lemma pairFold_eval (u i q eu ei:K)(f:Pair K→K)(hadd:∀x y,f (plus x y)=f x+f y)
 (hmul:∀x y,f (times u i q eu ei x y)=f x*f y)
 (a b:List (Pair K))(ps:List (Nat×Nat))(z:Pair K):
 f (ps.foldl (fun h p=>plus h (times u i q eu ei (pairAt a p.1) (pairAt b p.2))) z)=
 f z+(ps.map fun p=>f (pairAt a p.1)*f (pairAt b p.2)).sum:=by
 induction ps generalizing z with
 | nil=>simp
 | cons p ps ih=>simp [List.foldl_cons,ih,hadd,hmul,add_assoc]
lemma polyIndexPairs_eval (f:Nat×Nat→K)(m n k:Nat):
 ((polyIndexPairs m n k).map f).sum=∑a:Fin m,∑b:Fin n,if a.val+b.val=k then f (a.val,b.val) else 0:=by
 unfold polyIndexPairs
 rw [listSum_filter_map,listSum_flatMap_map]
 simp only [List.map_map,Function.comp_def,beq_iff_eq]
 rw [range_eq_ofFn m]
 simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def]
 apply Finset.sum_congr rfl
 intro a _
 rw [range_eq_ofFn n]
 simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def]
noncomputable def pairEvalPoly (f:Pair K→K)(a:List (Pair K)):K[X]:=
 polyOf (fun j:Fin a.length=>f (pairAt a j.val))
theorem pairAt_coeff (f:Pair K→K)(hz:f (scalarPair 0)=0)(a:List (Pair K))(j:Nat):
 f (pairAt a j)=(pairEvalPoly f a).coeff j:=by
 unfold pairEvalPoly
 rw [polyOf_coeff]
 by_cases h:j<a.length
 · simp [h]
 · simp [h,pairAt,List.getElem?_eq_none,hz]
theorem pairPolyMul_evalCoeff (u i q eu ei:K)(f:Pair K→K)(hz:f (scalarPair 0)=0)
 (hadd:∀x y,f (plus x y)=f x+f y)(hmul:∀x y,f (times u i q eu ei x y)=f x*f y)
 (a b:List (Pair K))(k:Nat):
 f (pairAt (pairPolyMul u i q eu ei a b) k)=
 ∑i:Fin a.length,∑j:Fin b.length,if i.val+j.val=k then f (pairAt a i.val)*f (pairAt b j.val) else 0:=by
 by_cases hk:k<a.length+b.length-1
 · unfold pairAt pairPolyMul
   simp only [List.getElem?_map,List.getElem?_range,hk,if_true,Option.map_some,Option.getD_some]
   rw [pairFold_eval u i q eu ei f hadd hmul, hz,zero_add,polyIndexPairs_eval]
   rfl
 · have hn:¬k<(pairPolyMul u i q eu ei a b).length:=by simpa [pairPolyMul] using hk
   rw [pairAt,List.getElem?_eq_none (Nat.le_of_not_lt hn),Option.getD_none,hz]
   symm
   apply Finset.sum_eq_zero
   intro x _
   apply Finset.sum_eq_zero
   intro y _
   have h:x.val+y.val≠k:=by omega
   simp [h]
#print axioms pairPolyMul_evalCoeff
end AtlasD6SourceCell