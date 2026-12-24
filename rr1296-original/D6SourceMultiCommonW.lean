import D6SourceMultiCommonG
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6MultiUpper D6FormalActualPorts D6LiteralTapes D6LiteralAdjMV Polynomial AdjoinRoot
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port I A
def sourceCommonW (d:I→A){m:Nat}(q:Fin m→A)(h t:Fin m→PA)(c:Fin m→Fin 9→PA)(tail:Fin 9→PA)(i:Fin m)(k:Fin 9):PA:=
 (List.finRange m).foldl (fun w j=>if j=i then w else pAdd d w (pMul (c j k) (pMul (h j) (pConst (crtQij q i j)))))
 (pAdd d (pMul (c i k) (t i)) (pMul (tail k) (pConst (qOut q i))))
lemma wFold_read (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0){m:Nat}(i:Fin m)(f:Fin m→PA)(l:List (Fin m))(p:PA):
 value φ d (l.foldl (fun w j=>if j=i then w else pAdd d w (f j)) p)=value φ d p+(l.map (fun j=>if j=i then 0 else value φ d (f j))).sum:=by
 induction l generalizing p with
 | nil=>simp
 | cons a l ih=>
   by_cases ha:a=i <;> simp [List.foldl_cons,ha,ih,value_add φ d _ _ hd,add_assoc]
lemma sum_skip {m:Nat}(i:Fin m)(f:Fin m→K):
 (∑ j,if j=i then 0 else f j)=∑j∈Finset.univ.erase i,f j:=by
 rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
 simp only [if_pos rfl,if_true,add_zero]
 apply Finset.sum_congr rfl
 intro j hj
 exact if_neg (Finset.mem_erase.mp hj).1
theorem sourceCommonW_coeff (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0){m:Nat}(q:Fin m→A)(h t:Fin m→PA)(c:Fin m→Fin 9→PA)(tail:Fin 9→PA)(i:Fin m)(k:Fin 9):
 value φ d (sourceCommonW d q h t c tail i k)=value φ d (c i k)*value φ d (t i)+Qi (φ∘q) i*value φ d (tail k)+∑j∈Finset.univ.erase i,value φ d (c j k)*(value φ d (h j)*Qij (φ∘q) i j):=by
 unfold sourceCommonW
 rw [wFold_read φ d hd]
 simp only [value_add φ d _ _ hd,value_mul,value_const]
 rw [←List.ofFn_eq_map,List.sum_ofFn,sum_skip]
 simp [Qi,Qij,qOut,crtQij,map_prod,Function.comp_apply,mul_assoc,mul_comm,mul_left_comm]
theorem sourceCommonW_read (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0){m:Nat}(q:Fin m→A)(h t:Fin m→PA)(c:Fin m→Fin 9→PA)(tail:Fin 9→PA)(i:Fin m):
 crtTapePoly φ d (sourceCommonW d q h t c tail i)=commonW (φ∘q) (value φ d∘h) (value φ d∘t) (fun i=>crtTapePoly φ d (c i)) (crtTapePoly φ d tail) i:=by
 ext j
 unfold crtTapePoly commonW
 simp only [finsetSum_coeff,coeff_add,coeff_mul_C,coeff_C_mul,polyOf_coeff,Function.comp_apply]
 by_cases hj:j<9
 · simp only [dif_pos hj,sourceCommonW_coeff φ d hd]
 · simp [hj]
#print axioms sourceCommonW_read
end AtlasD6SourceMultiCRT