import D6CleanFullBankMap
import D6CleanActualNeutral
import D6CleanDenseSpecialization
namespace AtlasD6GenericGuard
open AtlasD6FullBankMap AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualFourFold AtlasD6AllActualRoots AtlasD6ActualNeutral AtlasD6DenseSpecialization
noncomputable section
def bank:Fin 364→PP:=fullBankP (fun _=>1)
def guard:PP:=∏ j:Fin 364,bank j
lemma eval_bank (v:Fin 364→ℤ)(j:Fin 364):(ev v) (bank j)=d (fullBase (fun _=>1) v) v j := by
 have h:=congrFun (evalFullBank v (fun _=>1)) j
 simpa [bank,Function.comp_def] using h
lemma eval_neutral:(ev neutral) guard=1:=by
 simp only [guard,map_prod,eval_bank,neutral_roots,Finset.prod_const_one]
theorem guard_ne_zero:guard≠0:=by
 intro h
 have ht:=eval_neutral
 rw [h,map_zero] at ht
 norm_num at ht
theorem all_roots_of_guard (v:Fin 364→ℤ)(h:ev v guard≠0):∀j,d (fullBase (fun _=>1) v) v j≠0:=by
 intro j hj
 apply h
 simp only [guard,map_prod,eval_bank]
 exact Finset.prod_eq_zero (Finset.mem_univ j) hj
theorem specialize (p:PP)(H:∀v:Fin 364→ℤ,(∀j,d (fullBase (fun _=>1) v) v j≠0)→ev v p=0):p=0 :=by
 apply guard_grid_zero p guard guard_ne_zero
 intro v hv
 exact H v (all_roots_of_guard v hv)
#print axioms guard_ne_zero
#print axioms specialize
end
end AtlasD6GenericGuard