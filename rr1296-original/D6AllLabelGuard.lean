import D6CleanGenericGuard
set_option linter.all false
namespace AtlasD6AllLabelGuard
open MvPolynomial AtlasD6PolyEmbed364 AtlasD6ActualNeutral AtlasD6DenseSpecialization
noncomputable section
def roots:List Nat:=[137,139,143,145,149,151,155,157,161,163,167,169,171,173,181,207,209,211,213,215,217,228,230,241,252,274,284,317,358]
def isRoot (j:Fin 364):Bool:=roots.contains j.val
def nxt (j:Fin 364):Fin 364:=⟨(j.val+1)%364,by omega⟩
theorem neutral_at_root (j:Fin 364)(h:isRoot j=true):neutral j=0 ∧ neutral (nxt j)=1:=by
 rcases j with ⟨j,hj⟩
 simp [isRoot,roots] at h
 rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst j <;> norm_num [neutral,nxt]
def labelBank (Q:PP)(operand:Fin 364→PP)(j:Fin 364):PP:=
 if isRoot j then X j*operand j+X (nxt j)*Q else 1
def labelGuard (Q:PP)(operand:Fin 364→PP):PP:=∏ j:Fin 364,labelBank Q operand j
theorem label_neutral_roots (Q:PP)(operand:Fin 364→PP)(hq:ev neutral Q=1)(j:Fin 364):
 ev neutral (labelBank Q operand j)=1:=by
 by_cases h:isRoot j=true
 · have ht:=neutral_at_root j h
   simp [labelBank,h,map_add,map_mul,ev,ht.1,ht.2]
   simpa [ev] using hq
 · simp [labelBank,h]
theorem labelGuard_ne_zero (Q:PP)(operand:Fin 364→PP)(hq:ev neutral Q=1):labelGuard Q operand≠0:=by
 intro h
 have hg:ev neutral (labelGuard Q operand)=1:=by simp only [labelGuard,map_prod,label_neutral_roots Q operand hq,Finset.prod_const_one]
 rw [h,map_zero] at hg
 norm_num at hg
theorem label_specialize (Q:PP)(operand:Fin 364→PP)(hq:ev neutral Q=1)(p:PP)
 (H:∀ v:Fin 364→ℤ,(∀ j,ev v (labelBank Q operand j)≠0)→ev v p=0):p=0:=by
 apply guard_grid_zero p (labelGuard Q operand) (labelGuard_ne_zero Q operand hq)
 intro v hv
 apply H
 intro j hj
 apply hv
 simp only [labelGuard,map_prod]
 exact Finset.prod_eq_zero (Finset.mem_univ j) hj
#print axioms neutral_at_root
#print axioms labelGuard_ne_zero
#print axioms label_specialize
end
end AtlasD6AllLabelGuard