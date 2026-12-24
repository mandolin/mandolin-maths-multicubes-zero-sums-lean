import D6SourceStableError
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts
variable {I A V:Type*}[Fintype I][CommRing A][Nontrivial A][DecidableEq A]
local notation "C0" => Cell I A
lemma err_cell (d:V→I→A){u i eu ei:V→C0}(hu:Stable u)(hi:Stable i)(heu:StableError eu)(hei:StableError ei)(U J:Nat):
 StableError (fun v=>sourceErrorCell (d v) (u v) (i v) (eu v) (ei v) U J):=by
 by_cases hU:U≥3 <;> by_cases hJ:J≥2
 · simpa only [sourceErrorCell,if_pos hU,if_pos hJ,if_pos (Or.inl hU:U≥3∨J≥2)] using err_mul_stable (err_add d (err_mul_stable heu (stable_pow hi J)) (err_mul_stable hei (stable_plain 2))) (stable_pow hu (U%3))
 · simpa only [sourceErrorCell,if_pos hU,if_neg hJ,if_pos (Or.inl hU:U≥3∨J≥2)] using err_mul_stable (err_mul_stable heu (stable_pow hi J)) (stable_pow hu (U%3))
 · simpa only [sourceErrorCell,if_neg hU,if_pos hJ,if_pos (Or.inr hJ:U≥3∨J≥2)] using err_mul_stable (err_add d err_zero (err_mul_stable hei (stable_plain 1))) (stable_pow hu (U%3))
 · simpa only [sourceErrorCell,if_neg hU,if_neg hJ,if_neg (show ¬(U≥3∨J≥2) from fun h=>h.elim hU hJ)] using (err_zero (V:=V) (I:=I) (A:=A))
def errListFamily (d:V→I→A)(u i eu ei:V→C0)(x y:Fin 6→V→C0):List (V→C0):=
 (List.ofFn fun a:Fin 6=>List.ofFn fun b:Fin 6=>fun v=>
  sourceErrorTerm (x a v) (y b v) (sourceErrorCell (d v) (u v) (i v) (eu v) (ei v) (a.val%3+b.val%3) (a.val/3+b.val/3))).flatten
lemma errListFamily_map (d:V→I→A)(u i eu ei:V→C0)(x y:Fin 6→V→C0)(v:V):
 (errListFamily d u i eu ei x y).map (fun f=>f v)=sourceErrorList (d v) (u v) (i v) (eu v) (ei v) (fun j=>x j v) (fun j=>y j v):=by
 simp only [errListFamily,sourceErrorList,List.map_flatten,List.map_ofFn,Function.comp_def]
lemma err_product (d:V→I→A)(q:V→A){u i eu ei xe ye:V→C0}(hu:Stable u)(hi:Stable i)
 (heu:StableError eu)(hei:StableError ei)(hxe:StableError xe)(hye:StableError ye)
 (x y:Fin 6→V→C0)(hx:∀j,Stable (x j))(hy:∀j,Stable (y j)):
 StableError (fun v=>sourceKxErrorProduct (d v) (u v) (i v) (.plain (q v)) (eu v) (ei v) (fun j=>x j v) (fun j=>y j v) (xe v) (ye v)):=by
 have hh := err_add d (err_mul_stable hxe (stable_val_anyq d q hu hi hye y hy)) (stable_mul_err (stable_low d hu hi x hx) hye)
 have hl:∀ t∈errListFamily d u i eu ei x y,StableError t:=by
   intro t ht
   obtain ⟨l,hl,ht⟩:=List.mem_flatten.mp ht
   obtain ⟨a,rfl⟩:=List.mem_ofFn.mp hl
   obtain ⟨b,rfl⟩:=List.mem_ofFn.mp ht
   exact err_term (hx a) (hy b) (err_cell d hu hi heu hei _ _)
 have H:=err_fold d (errListFamily d u i eu ei x y) _ hh hl
 simpa only [errListFamily_map,sourceKxErrorProduct] using H
def StableKx (x:V→SourceKx I A):Prop:=(∀j,Stable (fun v=>(x v).c j))∧StableError (fun v=>(x v).e)
theorem stableKx_mul (d:V→I→A)(q:V→A){u i eu ei:V→C0}(hu:Stable u)(hi:Stable i)(heu:StableError eu)(hei:StableError ei)
 {x y:V→SourceKx I A}(hx:StableKx x)(hy:StableKx y):
 StableKx (fun v=>sourceKxMul (d v) (u v) (i v) (.plain (q v)) (eu v) (ei v) (x v) (y v)):=by
 exact ⟨fun j=>stable_lowMul d _ _ hx.1 hy.1 j,err_product d q hu hi heu hei hx.2 hy.2 _ _ hx.1 hy.1⟩
theorem stableKx_sub (d:V→I→A){x y:V→SourceKx I A}(hx:StableKx x)(hy:StableKx y):
 StableKx (fun v=>sourceKxSub (d v) (x v) (y v)):=by
 exact ⟨fun j=>stable_sub d (hx.1 j) (hy.1 j),err_add d hx.2 (err_neg hy.2)⟩
#print axioms stableKx_mul
#print axioms stableKx_sub
end AtlasD6SourceCell