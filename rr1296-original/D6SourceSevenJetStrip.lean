import D6SourceSevenJetCut
set_option linter.all false
namespace AtlasD6SevenActual
open Matrix Polynomial Finset
variable {R:Type*}[CommRing R]
theorem jet_strip_first (h:Nat)(n:R)(Q:R[X])(j:Fin (h+1)):
 jetEval (h+1) n (X*Q) 0 j.succ=jetEval h n Q 0 j:=by
 induction Q using Polynomial.induction_on' with
 | add f g hf hg =>
   rw [mul_add]
   simp only [jetEval,map_add,Matrix.add_apply]
   change jetEval (h+1) n (X*f) 0 j.succ+jetEval (h+1) n (X*g) 0 j.succ=
     jetEval h n f 0 j+jetEval h n g 0 j
   rw [hf,hg]
 | monomial k c =>
   rw [show X*monomial k c=monomial (k+1) c by rw [←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial];ring]
   unfold jetEval
   simp only [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.smul_apply,jet_pow_row,Fin.val_succ]
   by_cases hj:j.val<h
   · simp [hj,show j.val+1<h+1 by omega,show (k+1=j.val+1)↔k=j.val by omega]
   · simp [hj,show ¬j.val+1<h+1 by omega,show h+1≤k+1↔h≤k by omega,show k+1-(h+1)=k-h by omega]
lemma jet_left_mul_entry {h:Nat}(n:R)(A:Matrix (Fin (h+1)) (Fin (h+1)) R)(i j:Fin (h+1)):
 (jetX h n*A) i j=(if hi:i.val<h then A ⟨i.val+1,by omega⟩ j else 0)+(if i.val=h then n*A i j else 0):=by
 rw [Matrix.mul_apply]
 unfold jetX
 simp_rw [add_mul,Finset.sum_add_distrib]
 congr 1
 · by_cases hi:i.val<h
   · let t:Fin (h+1):=⟨i.val+1,by omega⟩
     rw [dif_pos hi]
     change (∑ a:Fin (h+1),(if i.val+1=a.val then 1 else 0)*A a j)=A t j
     rw [Finset.sum_eq_single t]
     · simp [t]
     · intro a ha hne
       have hne':¬i.val+1=a.val:=by intro e;apply hne;apply Fin.ext;change a.val=i.val+1;omega
       simp [hne']
     · simp
   · rw [dif_neg hi]; apply Finset.sum_eq_zero; intro a ha
     have hn:¬i.val+1=a.val:=by omega
     simp [hn]
 · by_cases hi:i.val=h
   · rw [if_pos hi]
     have he : ∀ a:Fin (h+1), (i=a ∧ a.val=h) ↔ a=i:=by
       intro a
       constructor <;> intro q
       · exact q.1.symm
       · subst a;exact ⟨rfl,hi⟩
     simp_rw [he,ite_mul,zero_mul]
     simp
   · rw [if_neg hi]; apply Finset.sum_eq_zero; intro a ha
     have hn:¬(i=a ∧ a.val=h):=by rintro ⟨rfl,hx⟩; exact hi hx
     simp [hn]
theorem jetEval_comm (h:Nat)(n:R)(Q:R[X]):
 jetX h n*jetEval h n Q=jetEval h n Q*jetX h n:=by
 unfold jetEval
 have hX: aeval (jetX h n) (X:R[X])=jetX h n:=Polynomial.aeval_X _
 calc
  _ = aeval (jetX h n) ((X:R[X])*Q) := by rw [map_mul,hX]
  _ = aeval (jetX h n) (Q*(X:R[X])) := by rw [mul_comm]
  _ = _ := by rw [map_mul,hX]
theorem jet_row_recurrence (h:Nat)(n:R)(Q:R[X])(i j:Fin (h+1))(hi:i.val<h)(hj:j.val≠0):
 jetEval h n Q ⟨i.val+1,by omega⟩ j=
 jetEval h n Q i ⟨j.val-1,by omega⟩+(if j.val=h then jetEval h n Q i j*n else 0):=by
 have he:=congrArg (fun M:Matrix (Fin (h+1)) (Fin (h+1)) R=>M i j) (jetEval_comm h n Q)
 rw [jet_left_mul_entry,jet_mul_entry] at he
 simpa [hi,hj,show i.val≠h by omega] using he
#print axioms jet_strip_first
#print axioms jet_row_recurrence
end AtlasD6SevenActual



