import D5FiveOpenSecant
import D5FiveOpenRankRelations
import Mathlib.Tactic.LinearCombination
namespace D5FiveOpenLinear
open D5FiveOpenRankBase D5FiveOpenRankRelations D5FiveOpenSecant Polynomial

theorem col_square (mode:Fin 4)(i:Fin 5)(t:ℚ):col mode (Fin.castAdd 5 i) t=(A t i)^2:=by fin_cases i <;> rfl
theorem col_linear (mode:Fin 4)(i:Fin 5)(t:ℚ):col mode (Fin.natAdd 5 i) t=A t i*L mode (A t):=by fin_cases i <;> rfl

theorem BAP_nonzero (P:Fin 5→ℚ)(hP:∃ i,P i≠0):B AP (PP P)≠0:=by
  intro E
  let v:Fin 10→ℚ:=![P 0,P 1,P 2,P 3,P 4,0,0,0,0,0]
  have V0 (i:Fin 5):v (Fin.castAdd 5 i)=P i:=by fin_cases i <;> rfl
  have V1 (i:Fin 5):v (Fin.natAdd 5 i)=0:=by fin_cases i <;> rfl
  have H (t:ℚ):∑ j,v j*col 3 j t=0:=by
    have H0:=congrArg (eval t) E
    rw [eval_bAP,eval_zero] at H0
    rw [Fin.sum_univ_add (a:=5) (b:=5)]
    simp only [V0,V1,col_square,col_linear,zero_mul,Finset.sum_const_zero,add_zero]
    simpa only [B,mul_comm] using H0
  have F:=rank3_relations v H
  obtain ⟨i,hi⟩:=hP
  exact hi (V0 i ▸ F (Fin.castAdd 5 i))

theorem actual_A_independent (v:Fin 5→ℚ)(hv:∃ i,v i≠0):
    ∑ i,C (v i)*AP i≠0:=by
  intro E
  let w:Fin 10→ℚ:=![0,0,0,0,0,v 0,v 1,v 2,v 3,v 4]
  have V0 (i:Fin 5):w (Fin.castAdd 5 i)=0:=by fin_cases i <;> rfl
  have V1 (i:Fin 5):w (Fin.natAdd 5 i)=v i:=by fin_cases i <;> rfl
  have H (t:ℚ):∑ j,w j*col 3 j t=0:=by
    have H0:=congrArg (evalRingHom t) E
    rw [map_sum,map_zero] at H0
    simp only [map_mul] at H0
    change (∑ i,eval t (C (v i))*eval t (AP i))=0 at H0
    have E0 (i:Fin 5):(AP i).eval t=A t i:=congrFun (eval_AP t) i
    simp only [eval_C,E0] at H0
    rw [Fin.sum_univ_add (a:=5) (b:=5)]
    simp only [V0,V1,col_square,col_linear,zero_mul,Finset.sum_const_zero,zero_add,←mul_assoc,←Finset.sum_mul,H0,zero_mul]
  have F:=rank3_relations w H
  obtain ⟨i,hi⟩:=hv
  exact hi (V1 i ▸ F (Fin.natAdd 5 i))

theorem BPA_nonzero (P:Fin 5→ℚ)(hP:∃ i,P i≠0):B (PP P) AP≠0:=by
  have H:∃ i,(P i)^2≠0:=by obtain ⟨i,hi⟩:=hP;exact ⟨i,pow_ne_zero _ hi⟩
  simpa only [B,PP,map_pow] using actual_A_independent (fun i=>(P i)^2) H

theorem mapL {R S:Type*}[Ring R][Ring S](f:R→+*S)(mode:Fin 4)(P:Fin 5→R):
    f (L mode P)=L mode (fun i=>f (P i)):=by
  fin_cases mode
  · change f (P 0+P 1)=f (P 0)+f (P 1);exact map_add ..
  · change f (P 2+P 3)=f (P 2)+f (P 3);exact map_add ..
  · change f (P 1+P 2)=f (P 1)+f (P 2);exact map_add ..
  · change f (P 0+P 1+P 2+P 3)=f (P 0)+f (P 1)+f (P 2)+f (P 3);simp only [map_add]

theorem L_T {R:Type*}[CommRing R](mode:Fin 4)(P Q:Fin 5→R):
    L mode (T Q P)=B Q P*L mode P-B P Q*L mode Q:=by
  fin_cases mode
  · change T Q P 0+T Q P 1=B Q P*(P 0+P 1)-B P Q*(Q 0+Q 1);simp only [T];ring
  · change T Q P 2+T Q P 3=B Q P*(P 2+P 3)-B P Q*(Q 2+Q 3);simp only [T];ring
  · change T Q P 1+T Q P 2=B Q P*(P 1+P 2)-B P Q*(Q 1+Q 2);simp only [T];ring
  · change T Q P 0+T Q P 1+T Q P 2+T Q P 3=B Q P*(P 0+P 1+P 2+P 3)-B P Q*(Q 0+Q 1+Q 2+Q 3);simp only [T];ring

def coeff (P:Fin 5→ℚ)(mode:Fin 4):Fin 10→ℚ:=
  ![L mode P*P 0,L mode P*P 1,L mode P*P 2,L mode P*P 3,L mode P*P 4,
    -(P 0)^2,-(P 1)^2,-(P 2)^2,-(P 3)^2,-(P 4)^2]
theorem coeff_first (P:Fin 5→ℚ)(mode:Fin 4)(i:Fin 5):coeff P mode (Fin.castAdd 5 i)=L mode P*P i:=by fin_cases i <;> rfl
theorem coeff_second (P:Fin 5→ℚ)(mode:Fin 4)(i:Fin 5):coeff P mode (Fin.natAdd 5 i)=-(P i)^2:=by fin_cases i <;> rfl

theorem relation_from_vanishing (P:Fin 5→ℚ)(mode:Fin 4)(h:L mode (YP P)=0):
    ∀ t:ℚ,∑ j,coeff P mode j*col mode j t=0:=by
  intro t
  have E:=congrArg (evalRingHom t) h
  rw [mapL,map_zero] at E
  change L mode (fun i=>eval t (YP P i))=0 at E
  rw [eval_YP,L_T] at E
  rw [Fin.sum_univ_add (a:=5) (b:=5)]
  simp only [coeff_first,coeff_second,col_square,col_linear,B,Fin.sum_univ_succ,Fin.sum_univ_zero] at E ⊢
  linear_combination E
#print axioms BAP_nonzero
#print axioms BPA_nonzero
#print axioms actual_A_independent
#print axioms relation_from_vanishing
end D5FiveOpenLinear
