import D5FiveOpenRank0
import D5FiveOpenRank1
import D5FiveOpenRank2
import D5FiveOpenRank3
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
namespace D5FiveOpenRankRelations
open D5FiveOpenRankBase
set_option maxHeartbeats 0
theorem A_cast (t:ℤ)(i:Fin 5):((A t i:ℤ):ℚ)=A (t:ℚ) i:=by
  fin_cases i <;> simp [A,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_neg]
theorem L_cast (mode:Fin 4)(t:ℤ):((L mode (A t):ℤ):ℚ)=L mode (A (t:ℚ)):=by
  fin_cases mode <;> norm_num [L,Int.cast_add,A_cast]
theorem col_cast (mode:Fin 4)(j:Fin 10)(t:ℤ):
    ((col mode j t:ℤ):ℚ)=col mode j (t:ℚ):=by
  unfold col
  split <;> simp [A_cast,L_cast,Int.cast_pow,Int.cast_mul]

def rel0:Fin 10→ℚ:=![1,-1,0,0,0,-1,1,0,0,0]
theorem rel0_zero (t:ℚ):∑ j,rel0 j*col 0 j t=0:=by
  norm_num [Fin.sum_univ_succ,rel0,col,L]
  <;> ring

theorem rank0_relations (v:Fin 10→ℚ)(H:∀ t:ℚ,∑ j,v j*col 0 j t=0):
    ∀ j,v j=v 6*rel0 j:=by
  let w:Fin 10→ℚ:=fun j=>v j-v 6*rel0 j
  have hw:w 6=0:=by simp [w,rel0]
  have HW (t:ℚ):∑ j,w j*col 0 j t=0:=by
    simp only [w,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,H,rel0_zero,mul_zero,sub_zero]
  have HM (i:Fin 9):∑ j,(D5FiveOpenRank0.M i j:ℚ)*w (D5FiveOpenRank0.selectCol j)=0:=by
    have E:=HW (i.val:ℚ)
    simp only [D5FiveOpenRank0.M,col_cast,Int.cast_natCast,Fin.sum_univ_succ,Fin.sum_univ_zero,D5FiveOpenRank0.selectCol,Matrix.cons_val_zero,Matrix.cons_val_succ]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at E
    change (w 0*col 0 0 (i.val:ℚ)+(w 1*col 0 1 (i.val:ℚ)+(w 2*col 0 2 (i.val:ℚ)+(w 3*col 0 3 (i.val:ℚ)+(w 4*col 0 4 (i.val:ℚ)+(w 5*col 0 5 (i.val:ℚ)+(w 6*col 0 6 (i.val:ℚ)+(w 7*col 0 7 (i.val:ℚ)+(w 8*col 0 8 (i.val:ℚ)+(w 9*col 0 9 (i.val:ℚ)+0))))))))))=0 at E
    change (col 0 0 (i.val:ℚ)*w 0+(col 0 1 (i.val:ℚ)*w 1+(col 0 2 (i.val:ℚ)*w 2+(col 0 3 (i.val:ℚ)*w 3+(col 0 4 (i.val:ℚ)*w 4+(col 0 5 (i.val:ℚ)*w 5+(col 0 7 (i.val:ℚ)*w 7+(col 0 8 (i.val:ℚ)*w 8+(col 0 9 (i.val:ℚ)*w 9+0)))))))))=0
    rw [hw,zero_mul] at E;linear_combination E
  have HI:=D5FiveOpenRank0.independent (fun j=>w (D5FiveOpenRank0.selectCol j)) HM
  have H0 (j:Fin 10):w j=0:=by
    fin_cases j <;> first | exact hw | exact HI 0 | exact HI 1 | exact HI 2 | exact HI 3 | exact HI 4 | exact HI 5 | exact HI 6 | exact HI 7 | exact HI 8
  intro j
  exact sub_eq_zero.mp (H0 j)
#print axioms rank0_relations

def rel1:Fin 10→ℚ:=![0,0,1,-1,0,0,0,-1,1,0]
theorem rel1_zero (t:ℚ):∑ j,rel1 j*col 1 j t=0:=by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change ((0:ℚ)*col 1 0 t+((0:ℚ)*col 1 1 t+((1:ℚ)*col 1 2 t+((-1:ℚ)*col 1 3 t+((0:ℚ)*col 1 4 t+((0:ℚ)*col 1 5 t+((0:ℚ)*col 1 6 t+((-1:ℚ)*col 1 7 t+((1:ℚ)*col 1 8 t+((0:ℚ)*col 1 9 t+0))))))))))=0
  have E1:col 1 2 t=(A t 2)^2:=rfl
  have E2:col 1 3 t=(A t 3)^2:=rfl
  have E3:col 1 7 t=A t 2*(A t 2+A t 3):=rfl
  have E4:col 1 8 t=A t 3*(A t 2+A t 3):=rfl
  rw [E1,E2,E3,E4]
  ring

theorem rank1_relations (v:Fin 10→ℚ)(H:∀ t:ℚ,∑ j,v j*col 1 j t=0):
    ∀ j,v j=v 8*rel1 j:=by
  let w:Fin 10→ℚ:=fun j=>v j-v 8*rel1 j
  have hw:w 8=0:=by simp [w,rel1]
  have HW (t:ℚ):∑ j,w j*col 1 j t=0:=by
    simp only [w,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,H,rel1_zero,mul_zero,sub_zero]
  have HM (i:Fin 9):∑ j,(D5FiveOpenRank1.M i j:ℚ)*w (D5FiveOpenRank1.selectCol j)=0:=by
    have E:=HW (i.val:ℚ)
    simp only [D5FiveOpenRank1.M,col_cast,Int.cast_natCast,Fin.sum_univ_succ,Fin.sum_univ_zero,D5FiveOpenRank1.selectCol,Matrix.cons_val_zero,Matrix.cons_val_succ]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at E
    change (w 0*col 1 0 (i.val:ℚ)+(w 1*col 1 1 (i.val:ℚ)+(w 2*col 1 2 (i.val:ℚ)+(w 3*col 1 3 (i.val:ℚ)+(w 4*col 1 4 (i.val:ℚ)+(w 5*col 1 5 (i.val:ℚ)+(w 6*col 1 6 (i.val:ℚ)+(w 7*col 1 7 (i.val:ℚ)+(w 8*col 1 8 (i.val:ℚ)+(w 9*col 1 9 (i.val:ℚ)+0))))))))))=0 at E
    change (col 1 0 (i.val:ℚ)*w 0+(col 1 1 (i.val:ℚ)*w 1+(col 1 2 (i.val:ℚ)*w 2+(col 1 3 (i.val:ℚ)*w 3+(col 1 4 (i.val:ℚ)*w 4+(col 1 5 (i.val:ℚ)*w 5+(col 1 6 (i.val:ℚ)*w 6+(col 1 7 (i.val:ℚ)*w 7+(col 1 9 (i.val:ℚ)*w 9+0)))))))))=0
    rw [hw,zero_mul] at E;linear_combination E
  have HI:=D5FiveOpenRank1.independent (fun j=>w (D5FiveOpenRank1.selectCol j)) HM
  have H0 (j:Fin 10):w j=0:=by
    fin_cases j <;> first | exact hw | exact HI 0 | exact HI 1 | exact HI 2 | exact HI 3 | exact HI 4 | exact HI 5 | exact HI 6 | exact HI 7 | exact HI 8
  intro j
  exact sub_eq_zero.mp (H0 j)
#print axioms rank1_relations

def rel2:Fin 10→ℚ:=![0,1,-1,0,0,0,-1,1,0,0]
theorem rel2_zero (t:ℚ):∑ j,rel2 j*col 2 j t=0:=by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change ((0:ℚ)*col 2 0 t+((1:ℚ)*col 2 1 t+((-1:ℚ)*col 2 2 t+((0:ℚ)*col 2 3 t+((0:ℚ)*col 2 4 t+((0:ℚ)*col 2 5 t+((-1:ℚ)*col 2 6 t+((1:ℚ)*col 2 7 t+((0:ℚ)*col 2 8 t+((0:ℚ)*col 2 9 t+0))))))))))=0
  have E1:col 2 1 t=(A t 1)^2:=rfl
  have E2:col 2 2 t=(A t 2)^2:=rfl
  have E3:col 2 6 t=A t 1*(A t 1+A t 2):=rfl
  have E4:col 2 7 t=A t 2*(A t 1+A t 2):=rfl
  rw [E1,E2,E3,E4]
  ring

theorem rank2_relations (v:Fin 10→ℚ)(H:∀ t:ℚ,∑ j,v j*col 2 j t=0):
    ∀ j,v j=v 7*rel2 j:=by
  let w:Fin 10→ℚ:=fun j=>v j-v 7*rel2 j
  have hw:w 7=0:=by simp [w,rel2]
  have HW (t:ℚ):∑ j,w j*col 2 j t=0:=by
    simp only [w,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,H,rel2_zero,mul_zero,sub_zero]
  have HM (i:Fin 9):∑ j,(D5FiveOpenRank2.M i j:ℚ)*w (D5FiveOpenRank2.selectCol j)=0:=by
    have E:=HW (i.val:ℚ)
    simp only [D5FiveOpenRank2.M,col_cast,Int.cast_natCast,Fin.sum_univ_succ,Fin.sum_univ_zero,D5FiveOpenRank2.selectCol,Matrix.cons_val_zero,Matrix.cons_val_succ]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at E
    change (w 0*col 2 0 (i.val:ℚ)+(w 1*col 2 1 (i.val:ℚ)+(w 2*col 2 2 (i.val:ℚ)+(w 3*col 2 3 (i.val:ℚ)+(w 4*col 2 4 (i.val:ℚ)+(w 5*col 2 5 (i.val:ℚ)+(w 6*col 2 6 (i.val:ℚ)+(w 7*col 2 7 (i.val:ℚ)+(w 8*col 2 8 (i.val:ℚ)+(w 9*col 2 9 (i.val:ℚ)+0))))))))))=0 at E
    change (col 2 0 (i.val:ℚ)*w 0+(col 2 1 (i.val:ℚ)*w 1+(col 2 2 (i.val:ℚ)*w 2+(col 2 3 (i.val:ℚ)*w 3+(col 2 4 (i.val:ℚ)*w 4+(col 2 5 (i.val:ℚ)*w 5+(col 2 6 (i.val:ℚ)*w 6+(col 2 8 (i.val:ℚ)*w 8+(col 2 9 (i.val:ℚ)*w 9+0)))))))))=0
    rw [hw,zero_mul] at E;linear_combination E
  have HI:=D5FiveOpenRank2.independent (fun j=>w (D5FiveOpenRank2.selectCol j)) HM
  have H0 (j:Fin 10):w j=0:=by
    fin_cases j <;> first | exact hw | exact HI 0 | exact HI 1 | exact HI 2 | exact HI 3 | exact HI 4 | exact HI 5 | exact HI 6 | exact HI 7 | exact HI 8
  intro j
  exact sub_eq_zero.mp (H0 j)
#print axioms rank2_relations

theorem rank3_relations (v:Fin 10→ℚ)(H:∀ t:ℚ,∑ j,v j*col 3 j t=0):∀ j,v j=0:=by
  apply D5FiveOpenRank3.independent v
  intro i
  have E:=H (i.val:ℚ)
  simp only [D5FiveOpenRank3.M,col_cast,Int.cast_natCast,Fin.sum_univ_succ,Fin.sum_univ_zero,D5FiveOpenRank3.selectCol,Matrix.cons_val_zero,Matrix.cons_val_succ]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at E
  change (v 0*col 3 0 (i.val:ℚ)+(v 1*col 3 1 (i.val:ℚ)+(v 2*col 3 2 (i.val:ℚ)+(v 3*col 3 3 (i.val:ℚ)+(v 4*col 3 4 (i.val:ℚ)+(v 5*col 3 5 (i.val:ℚ)+(v 6*col 3 6 (i.val:ℚ)+(v 7*col 3 7 (i.val:ℚ)+(v 8*col 3 8 (i.val:ℚ)+(v 9*col 3 9 (i.val:ℚ)+0))))))))))=0 at E
  change (col 3 0 (i.val:ℚ)*v 0+(col 3 1 (i.val:ℚ)*v 1+(col 3 2 (i.val:ℚ)*v 2+(col 3 3 (i.val:ℚ)*v 3+(col 3 4 (i.val:ℚ)*v 4+(col 3 5 (i.val:ℚ)*v 5+(col 3 6 (i.val:ℚ)*v 6+(col 3 7 (i.val:ℚ)*v 7+(col 3 8 (i.val:ℚ)*v 8+(col 3 9 (i.val:ℚ)*v 9+0))))))))))=0
  linear_combination E
#print axioms rank3_relations
end D5FiveOpenRankRelations
