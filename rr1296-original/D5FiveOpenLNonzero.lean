import D5FiveOpenLinear
namespace D5FiveOpenLNonzero
open D5FiveOpenRankBase D5FiveOpenRankRelations D5FiveOpenSecant D5FiveOpenLinear
theorem L_nonzero (P:Fin 5→ℚ)(hP:∃ i,P i≠0)(mode:Fin 4):L mode (YP P)≠0:=by
  intro h
  have H0 (j:Fin 10):coeff P mode j=0:=by
    fin_cases mode
    · have F:=rank0_relations (coeff P 0) (relation_from_vanishing P 0 h)
      have E1:L 0 P*P 0=coeff P 0 6:=by
        have H:=F 0
        change L 0 P*P 0=coeff P 0 6*1 at H
        simpa only [mul_one] using H
      have E2:L 0 P*P 1= -coeff P 0 6:=by
        have H:=F 1
        change L 0 P*P 1=coeff P 0 6*(-1) at H
        simpa only [mul_neg,mul_one] using H
      have E:(L 0 P)^2=0:=by
        have EL:L 0 P=P 0+P 1:=rfl
        rw [EL] at E1 E2 ⊢
        linear_combination E1+E2
      have hL:L 0 P=0:=by by_contra H;exact pow_ne_zero 2 H E
      have hO:coeff P 0 6=0:=by rw [hL,zero_mul] at E1;exact E1.symm
      change coeff P 0 j=0;rw [F,hO,zero_mul]
    · have F:=rank1_relations (coeff P 1) (relation_from_vanishing P 1 h)
      have E1:L 1 P*P 2=coeff P 1 8:=by
        have H:=F 2
        change L 1 P*P 2=coeff P 1 8*1 at H
        simpa only [mul_one] using H
      have E2:L 1 P*P 3= -coeff P 1 8:=by
        have H:=F 3
        change L 1 P*P 3=coeff P 1 8*(-1) at H
        simpa only [mul_neg,mul_one] using H
      have E:(L 1 P)^2=0:=by
        have EL:L 1 P=P 2+P 3:=rfl
        rw [EL] at E1 E2 ⊢
        linear_combination E1+E2
      have hL:L 1 P=0:=by by_contra H;exact pow_ne_zero 2 H E
      have hO:coeff P 1 8=0:=by rw [hL,zero_mul] at E1;exact E1.symm
      change coeff P 1 j=0;rw [F,hO,zero_mul]
    · have F:=rank2_relations (coeff P 2) (relation_from_vanishing P 2 h)
      have E1:L 2 P*P 1=coeff P 2 7:=by
        have H:=F 1
        change L 2 P*P 1=coeff P 2 7*1 at H
        simpa only [mul_one] using H
      have E2:L 2 P*P 2= -coeff P 2 7:=by
        have H:=F 2
        change L 2 P*P 2=coeff P 2 7*(-1) at H
        simpa only [mul_neg,mul_one] using H
      have E:(L 2 P)^2=0:=by
        have EL:L 2 P=P 1+P 2:=rfl
        rw [EL] at E1 E2 ⊢
        linear_combination E1+E2
      have hL:L 2 P=0:=by by_contra H;exact pow_ne_zero 2 H E
      have hO:coeff P 2 7=0:=by rw [hL,zero_mul] at E1;exact E1.symm
      change coeff P 2 j=0;rw [F,hO,zero_mul]
    · exact rank3_relations (coeff P 3) (relation_from_vanishing P 3 h) j
  obtain ⟨i,hi⟩:=hP
  have E:-(P i)^2=0:=by
    fin_cases i
    · exact H0 5
    · exact H0 6
    · exact H0 7
    · exact H0 8
    · exact H0 9
  exact (neg_ne_zero.mpr (pow_ne_zero 2 hi)) E
#print axioms L_nonzero
end D5FiveOpenLNonzero
