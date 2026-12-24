import D6RankListShortCore
namespace D6RankListInverseCore
open D6RankListShortCore D6RankFourSmallCancel D6RankTwoCore D6RankTwoKernelCore D6DirectListSum RR1296D3DenseCancellation
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
variable {K:Type}[Lean.Grind.CommRing K]
theorem sum_delta (S:List Nat)(hn:S.Nodup)(f:Nat→K)(r:Nat):
 sumR (S.map (fun p=>δ r p*f p))=if r∈S then f r else 0:=by
 by_cases h:r∈S
 · have E:sumR (S.map (fun p=>δ r p*f p))=dot S f (fun p=>δ p r):=by
     unfold dot
     apply sumR_congr;intro p hp
     rw [delta_sym r p];grind
   rw [E,dot_delta S hn f r h,if_pos h]
 · rw [if_neg h]
   have E:sumR (S.map (fun p=>δ r p*f p))=sumR (S.map (fun _=>0)):=by
     apply sumR_congr
     intro p hp
     have H:r≠p:=by intro H;subst p;exact h hp
     unfold δ
     rw [if_neg H];grind
   rw [E]
   exact sumR_zero S
def corr (js S:List Nat)(C V CB:Nat→Nat→K)(p c:Nat):K:=
 dot S (CB p) (fun q=>VC js (V q) C c)
def newInv (js S:List Nat)(C V CB:Nat→Nat→K)(D:K)(r c:Nat):K:=
 D*C r c-sumR (S.map (fun p=>corr js S C V CB p c*C r p))
theorem update_old_col (js S:List Nat)(hn:S.Nodup)(A C V:Nat→Nat→K)(d:K)
 (hAC:∀r∈js,∀c∈js,dot js (A r) (fun j=>C j c)=d*δ r c)
 (r c:Nat)(hr:r∈js)(hc:c∈js):
 dot js (updateList A S V r) (fun j=>C j c)=d*δ r c+(if r∈S then VC js (V r) C c else 0):=by
 rw [updateList_dot,hAC r hr c hc,sum_delta S hn]
 rfl
theorem small_right_corr (js S:List Nat)(hn:S.Nodup)(C V CB:Nat→Nat→K)(d D:K)
 (hBC:∀r∈S,∀c∈S,dot S (smallB js C V d r) (fun j=>CB j c)=D*δ r c)
 (r c:Nat)(hr:r∈S):
 dot S (smallB js C V d r) (fun p=>corr js S C V CB p c)=D*VC js (V r) C c:=by
 unfold corr
 rw [←dot_assoc]
 have E:=dot_congr S (fun j=>dot S (smallB js C V d r) (fun k=>CB k j)) (fun q=>VC js (V q) C c)
    (fun j=>D*δ r j) (fun q=>VC js (V q) C c)
    (fun j hj=>hBC r hr j hj) (fun j hj=>rfl)
 rw [E,dot_scale_left,dot_comm S (fun j=>δ r j)]
 have Q:(fun j:Nat=>(δ r j:K))=(fun j=>δ j r):=by funext j;exact delta_sym r j
 rw [Q,dot_delta S hn _ r hr]
theorem newInv_right (js S:List Nat)(hn:S.Nodup)(A C V CB:Nat→Nat→K)(d D:K)
 (hs:∀p∈S,p∈js)
 (hAC:∀r∈js,∀c∈js,dot js (A r) (fun j=>C j c)=d*δ r c)
 (hBC:∀r∈S,∀c∈S,dot S (smallB js C V d r) (fun j=>CB j c)=D*δ r c)
 (r c:Nat)(hr:r∈js)(hc:c∈js):
 dot js (updateList A S V r) (fun j=>newInv js S C V CB D j c)=d*D*δ r c:=by
 unfold newInv
 rw [dot_sub_right,dot_scale_right,dot_sum_right,update_old_col js S hn A C V d hAC r c hr hc]
 have E:sumR (S.map (fun p=>dot js (updateList A S V r) (fun j=>corr js S C V CB p c*C j p)))=
    sumR (S.map (fun p=>corr js S C V CB p c*(d*δ r p+(if r∈S then VC js (V r) C p else 0)))):=by
   apply sumR_congr
   intro p hp
   rw [dot_scale_right,update_old_col js S hn A C V d hAC r p hr (hs p hp)]
 rw [E]
 by_cases h:r∈S
 · have Q:sumR (S.map (fun p=>corr js S C V CB p c*(d*δ r p+(if r∈S then VC js (V r) C p else 0))))=
      dot S (smallB js C V d r) (fun p=>corr js S C V CB p c):=by
     unfold dot smallB
     apply sumR_congr;intro p hp
     rw [if_pos h];grind
   rw [Q,small_right_corr js S hn C V CB d D hBC r c h,if_pos h]
   grind
 · have Q:sumR (S.map (fun p=>corr js S C V CB p c*(d*δ r p+(if r∈S then VC js (V r) C p else 0))))=0:=by
     have R:sumR (S.map (fun p=>corr js S C V CB p c*(d*δ r p+(if r∈S then VC js (V r) C p else 0))))=sumR (S.map (fun _=>0)):=by
       apply sumR_congr;intro p hp
       have H:r≠p:=by intro H;subst p;exact h hp
       unfold δ;rw [if_neg H,if_neg h];grind
     rw [R];exact sumR_zero S
   rw [Q,if_neg h]
   grind
theorem inverse_left_of_unique (js:List Nat)(hn:js.Nodup)(A C:Nat→Nat→K)(d:K)
 (hAC:∀r∈js,∀c∈js,dot js (A r) (fun j=>C j c)=d*δ r c)
 (huniq:∀Z:Nat→K,(∀r∈js,dot js (A r) Z=0)→∀r∈js,Z r=0)
 (r c:Nat)(hr:r∈js)(hc:c∈js):
 dot js (C r) (fun j=>A j c)=d*δ r c:=by
 let Z:=fun j=>dot js (C j) (fun k=>A k c)-d*δ j c
 have H:∀a∈js,dot js (A a) Z=0:=by
   intro a ha
   unfold Z
   rw [dot_sub_right,←dot_assoc,dot_scale_right,dot_delta js hn (A a) c hc]
   have E:=dot_congr js (fun j=>dot js (A a) (fun k=>C k j)) (fun j=>A j c)
     (fun j=>d*δ a j) (fun j=>A j c)
     (fun j hj=>hAC a ha j hj) (fun j hj=>rfl)
   rw [E,dot_scale_left,dot_comm js (fun j=>δ a j)]
   have Q:(fun j:Nat=>(δ a j:K))=(fun j=>δ j a):=by funext j;exact delta_sym a j
   rw [Q,dot_delta js hn _ a ha]
   grind
 have Q:=huniq Z H r hr
 unfold Z at Q
 grind
#print axioms sum_delta
#print axioms update_old_col
#print axioms small_right_corr
#print axioms newInv_right
#print axioms inverse_left_of_unique
end D6RankListInverseCore