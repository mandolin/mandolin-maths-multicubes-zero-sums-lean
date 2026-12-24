import D6SourceSevenJetStrip
import D6SourceSevenJetUpper
set_option linter.all false
namespace AtlasD6SevenActual
open Matrix Polynomial
variable {R:Type*}[CommRing R]
def jetStripRows (h:Nat)(n:R)(A:Matrix (Fin (h+1)) (Fin (h+1)) R):Prop:=
 (∀ i j:Fin (h+1), j.val < i.val → A i j=0) ∧
 (∀ i j:Fin (h+1), (hi:i.val<h)→(hj:j.val≠0)→
 A ⟨i.val+1,by omega⟩ j=A i ⟨j.val-1,by omega⟩+(if j.val=h then A i j*n else 0))
theorem jet_rows_unique (h:Nat)(n:R)(A B:Matrix (Fin (h+1)) (Fin (h+1)) R)
 (ha:jetStripRows h n A)(hb:jetStripRows h n B)(hc:∀j,A 0 j=B 0 j):A=B:=by
 ext i j
 induction i using Fin.induction generalizing j with
 | zero => exact hc j
 | succ i ih =>
   by_cases hj:j.val < i.succ.val
   · rw [ha.1 _ _ hj,hb.1 _ _ hj]
   · have hi:i.castSucc.val<h:=i.isLt
     have h0:j.val≠0:=by simp only [Fin.val_succ] at hj;omega
     have hA:=ha.2 i.castSucc j hi h0
     have hB:=hb.2 i.castSucc j hi h0
     change A i.succ j = _ at hA
     change B i.succ j = _ at hB
     rw [hA,hB,ih,ih]
theorem jetEval_rows (h:Nat)(n:R)(Q:R[X]):
 jetStripRows h n (jetEval h n Q):=⟨jetEval_lower_zero h n Q,jet_row_recurrence h n Q⟩
theorem actual_strip_correct (h:Nat)(n:R)(Q:R[X])
 (A:Matrix (Fin (h+1)) (Fin (h+1)) R)(ha:jetStripRows h n A)
 (h0:∀j,A 0 j=jetEval (h+1) n (X*Q) 0 j.succ):
 A=jetEval h n Q:=jet_rows_unique h n A _ ha (jetEval_rows h n Q) (fun j=>(h0 j).trans (jet_strip_first h n Q j))
def skipOne {h:Nat}(A:Matrix (Fin (h+2)) (Fin (h+2)) R):Matrix (Fin (h+1)) (Fin (h+1)) R:=
 fun i j=>A i.succ j.succ
theorem skip_one_eval (h:Nat)(n:R)(Q:R[X]):
 skipOne (jetEval (h+1) n Q)=jetEval h n Q:=by
 apply jet_rows_unique h n _ _ ?_ (jetEval_rows h n Q) ?_
 · constructor
   · intro i j hj
     unfold skipOne
     apply jetEval_lower_zero
     simpa using hj
   · intro i j hi hj
     unfold skipOne
     have hr:=jet_row_recurrence (h+1) n Q i.succ j.succ (by simpa using hi) (by simp)
     have he:(⟨i.val+1,by omega⟩:Fin (h+1)).succ=⟨i.succ.val+1,by simp only [Fin.val_succ];omega⟩:=by apply Fin.ext; rfl
     have he2:(⟨j.val-1,by omega⟩:Fin (h+1)).succ=⟨j.succ.val-1,by omega⟩:=by apply Fin.ext; change j.val-1+1=j.val+1-1;omega
     simpa only [he,he2,Fin.val_succ,show j.val+1=h+1↔j.val=h by omega] using hr
 · intro j
   unfold skipOne
   have he:jetEval (h+1) n (X*Q)=jetX (h+1) n*jetEval (h+1) n Q:=by
     simp [jetEval,map_mul,Polynomial.aeval_X]
   have hc:=congrArg (fun A:Matrix (Fin (h+2)) (Fin (h+2)) R=>A 0 j.succ) he
   rw [jet_left_mul_entry] at hc
   simp only [Fin.val_zero,show 0<h+1 by omega,dif_pos,show 0≠h+1 by omega,if_false,add_zero] at hc
   change jetEval (h+1) n (X*Q) 0 j.succ=jetEval (h+1) n Q (Fin.succ (0:Fin (h+1))) j.succ at hc
   exact hc.symm.trans (jet_strip_first h n Q j)
#print axioms actual_strip_correct
#print axioms skip_one_eval
end AtlasD6SevenActual

