import D5FiveOpenNonconstancy
import D5RayNormalizeFive
namespace D5ActualFiveOpen
open D5FiveOpenNonconstancy D5FiveOpenDegree D5FiveOpenLinear D5FiveOpenRankBase D5FiveOpenSecant D5RayNormalizeFive Polynomial

theorem choose_actual_rational (P:Fin 5→ℚ)(hP:∃ i,P i≠0)(hC:cubic P=0):
    ∃ t:ℕ,t≤96∧B (A (t:ℚ)) P≠0∧
      let Y:=T (A (t:ℚ)) P
      cubic Y=0∧Y 0+Y 1≠0∧Y 2+Y 3≠0∧Y 0+Y 1+Y 2+Y 3≠0∧Y 1+Y 2≠0∧
      (Y 0+Y 1)*(Y 0-Y 1)^2+(Y 2+Y 3)*(Y 2-Y 3)^2≠0:=by
  obtain ⟨t,ht,H⟩:=choose_97 P (guard_nonzero P hP)
  let Y:=T (A (t:ℚ)) P
  have E (mode:Fin 4):(L mode (YP P)).eval (t:ℚ)=L mode Y:=by
    change (evalRingHom (t:ℚ)) (L mode (YP P))=_
    rw [mapL]
    exact congrArg (L mode) (eval_YP P t)
  have EZ:(YP P 4).eval (t:ℚ)=Y 4:=congrFun (eval_YP P t) 4
  have HE:(D5FiveOpenDegree.guard P).eval (t:ℚ)=B (A (t:ℚ)) P*L 0 Y*L 1 Y*L 2 Y*L 3 Y*((L 0 Y)^3+(L 1 Y)^3+4*(Y 4)^3):=by
    simp only [D5FiveOpenDegree.guard,normP,eval_mul,eval_add,eval_pow,eval_bAP,E,EZ]
    simp
  rw [HE] at H
  have hB:B (A (t:ℚ)) P≠0:=by intro Z;rw [Z,zero_mul,zero_mul,zero_mul,zero_mul,zero_mul] at H;exact H rfl
  have hU:L 0 Y≠0:=by intro Z;rw [Z,mul_zero,zero_mul,zero_mul,zero_mul,zero_mul] at H;exact H rfl
  have hV:L 1 Y≠0:=by intro Z;rw [Z,mul_zero,zero_mul,zero_mul,zero_mul] at H;exact H rfl
  have hL:L 2 Y≠0:=by intro Z;rw [Z,mul_zero,zero_mul,zero_mul] at H;exact H rfl
  have hS:L 3 Y≠0:=by intro Z;rw [Z,mul_zero,zero_mul] at H;exact H rfl
  have hN:(L 0 Y)^3+(L 1 Y)^3+4*(Y 4)^3≠0:=by intro Z;rw [Z,mul_zero] at H;exact H rfl
  have hYc:cubic Y=0:=T_cubic (A (t:ℚ)) P (A_cubic _) hC
  have hK:(Y 0+Y 1)*(Y 0-Y 1)^2+(Y 2+Y 3)*(Y 2-Y 3)^2≠0:=by
    intro E
    apply hN
    change (Y 0+Y 1)^3+(Y 2+Y 3)^3+4*(Y 4)^3=0
    simp only [cubic,Fin.sum_univ_succ,Fin.sum_univ_zero] at hYc
    change Y 0^3+(Y 1^3+(Y 2^3+(Y 3^3+(Y 4^3+0))))=0 at hYc
    linear_combination 4*hYc-3*E
  exact ⟨t,ht,hB,hYc,hU,hV,hS,hL,hK⟩

/-- Actual first 97-choice source lemma for any nonzero integer P,
    retaining exact integer raw secant Y=dQ, not merely proportional
    independently chosen target. -/
theorem choose_actual_integer (P:Fin 5→ℤ)(hP:∃ i,P i≠0)(hC:cubic P=0):
    ∃ t:ℕ,t≤96∧B (A (t:ℤ)) P≠0∧
      ∃ d:ℤ,0<d∧∃ Q c:Fin 5→ℤ,(∀ i,T (A (t:ℤ)) P i=d*Q i)∧∑ i,c i*Q i=1∧
        cubic Q=0∧Q 0+Q 1≠0∧Q 2+Q 3≠0∧Q 0+Q 1+Q 2+Q 3≠0∧Q 1+Q 2≠0∧
        (Q 0+Q 1)*(Q 0-Q 1)^2+(Q 2+Q 3)*(Q 2-Q 3)^2≠0:=by
  let p:Fin 5→ℚ:=fun i=>P i
  have hp:∃ i,p i≠0:=by obtain ⟨i,hi⟩:=hP;exact ⟨i,by change (P i:ℚ)≠0;exact_mod_cast hi⟩
  have hc:cubic p=0:=by
    simp [cubic,Fin.sum_univ_succ,p] at hC ⊢
    exact_mod_cast hC
  obtain ⟨t,ht,hB,hYc,hU,hV,hS,hL,hK⟩:=choose_actual_rational p hp hc
  let Y:=T (A (t:ℤ)) P
  let y:=T (A (t:ℚ)) p
  have hA:(fun i=>((A (t:ℤ) i:ℤ):ℚ))=A (t:ℚ):=by
    have H:=map_A (Int.castRingHom ℚ) (t:ℤ)
    change (fun i=>((A (t:ℤ) i:ℤ):ℚ))=A ((t:ℤ):ℚ) at H
    simpa only [Int.cast_natCast] using H
  have hY (i:Fin 5):(Y i:ℚ)=y i:=by
    have H:=map_T (Int.castRingHom ℚ) (A (t:ℤ)) P
    change (fun i=>(Y i:ℚ))=T (fun i=>((A (t:ℤ) i:ℤ):ℚ)) p at H
    rw [hA] at H
    exact congrFun H i
  have hBz:B (A (t:ℤ)) P≠0:=by
    intro E
    apply hB
    have H:=map_B (Int.castRingHom ℚ) (A (t:ℤ)) P
    change ((B (A (t:ℤ)) P:ℤ):ℚ)=B (fun i=>((A (t:ℤ) i:ℤ):ℚ)) p at H
    rw [hA,E,Int.cast_zero] at H
    exact H.symm
  change y 0+y 1≠0 at hU
  change y 2+y 3≠0 at hV
  change y 0+y 1+y 2+y 3≠0 at hS
  change y 1+y 2≠0 at hL
  change (y 0+y 1)*(y 0-y 1)^2+(y 2+y 3)*(y 2-y 3)^2≠0 at hK
  have hUz:Y 0+Y 1≠0:=by intro E;apply hU;rw [←hY,←hY,←Int.cast_add,E,Int.cast_zero]
  have hVz:Y 2+Y 3≠0:=by intro E;apply hV;rw [←hY,←hY,←Int.cast_add,E,Int.cast_zero]
  have hSz:Y 0+Y 1+Y 2+Y 3≠0:=by intro E;apply hS;simp only [←hY,←Int.cast_add,E,Int.cast_zero]
  have hLz:Y 1+Y 2≠0:=by intro E;apply hL;rw [←hY,←hY,←Int.cast_add,E,Int.cast_zero]
  have hKz:(Y 0+Y 1)*(Y 0-Y 1)^2+(Y 2+Y 3)*(Y 2-Y 3)^2≠0:=by
    intro E;apply hK;simp only [←hY,←Int.cast_add,←Int.cast_sub,←Int.cast_mul,←Int.cast_pow,E,Int.cast_zero]
  have hn:∃ i,Y i≠0:=by by_contra! H;exact hUz (by rw [H,H,zero_add])
  obtain ⟨d,hd,Q,c,HQ,hPri⟩:=normalize_five Y hn
  have hCY:cubic Y=0:=T_cubic (A (t:ℤ)) P (A_cubic _) hC
  refine ⟨t,ht,hBz,d,hd,Q,c,HQ,hPri,?_,?_,?_,?_,?_,?_⟩
  · unfold cubic at hCY ⊢
    simp only [HQ,mul_pow,←Finset.mul_sum] at hCY
    exact (mul_eq_zero.mp hCY).resolve_left (pow_ne_zero _ (ne_of_gt hd))
  · intro E;apply hUz;rw [HQ,HQ,←mul_add,E,mul_zero]
  · intro E;apply hVz;rw [HQ,HQ,←mul_add,E,mul_zero]
  · intro E;apply hSz;simp only [HQ];linear_combination d*E
  · intro E;apply hLz;rw [HQ,HQ,←mul_add,E,mul_zero]
  · intro E;apply hKz;simp only [HQ];linear_combination d^3*E
#print axioms choose_actual_rational
#print axioms choose_actual_integer
end D5ActualFiveOpen
