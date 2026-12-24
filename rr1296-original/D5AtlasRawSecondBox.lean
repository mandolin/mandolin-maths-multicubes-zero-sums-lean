import D5AtlasRawSecondLocal
namespace D5AtlasRawSecondBox
open Polynomial D5AtlasRawSecondLocal D5AtlasRawAxes D5RayMove
noncomputable section
variable {K:Type*}[Field K]
theorem cap (a b c:K): (C a*Polynomial.X^2+C b*Polynomial.X+C c:K[X]).natDegree≤2:=by
  have A:(C a*Polynomial.X^2:K[X]).natDegree≤2:=le_trans natDegree_mul_le (by simp only [natDegree_C,natDegree_X_pow];omega)
  have B:(C b*Polynomial.X:K[X]).natDegree≤2:=le_trans natDegree_mul_le (by simp only [natDegree_C,natDegree_X];omega)
  have C0:(C c:K[X]).natDegree≤2:=by simp only [natDegree_C];omega
  have H:(C a*Polynomial.X^2+C b*Polynomial.X:K[X]).natDegree≤2:=by simpa only [max_self] using natDegree_add_le_of_le A B
  simpa only [max_self] using natDegree_add_le_of_le H C0
theorem dp_degree (B v:K):(dP B v).natDegree≤2:=by
  have H:=cap (1:K) 0 (v*B)
  simpa only [dP,map_one,one_mul,map_zero,zero_mul,add_zero] using H
theorem vp_degree (B v A H E:K):(vP B v A H E).natDegree≤2:=by
  have C0:=cap A (-(B*H)) (v*E*B)
  simpa only [vP,map_neg,neg_mul,sub_eq_add_neg] using C0
theorem yp_degree (Q:Fin 5→K):(yRawP Q).natDegree≤2:=by
  have C0:=cap (Q 1-Q 3) (-((Q 0+Q 2)*(Q 0-Q 2))) ((Q 1+Q 4)*(Q 0+Q 2)*(Q 4-Q 3))
  simpa only [yRawP,map_neg,neg_mul,sub_eq_add_neg] using C0
theorem zp_degree (Q:Fin 5→K):(zRawP Q).natDegree≤2:=cap _ _ _
theorem dp_nonzero (B v:K):dP B v≠0:=by
  intro E
  have H:=congrArg (fun f:K[X]=>f.coeff 2) E
  simp [dP,coeff_add,coeff_C,coeff_X_pow] at H
/-- Actual same raw Q provides one second affine center (a,1)
    with D2', V units and no simultaneous Y=Z=0 (hence no
    simultaneous X=Y=Z=0). B itself is retained as a unit. -/
theorem second_box [Fintype K](Q:Fin 5→K)(hcard:6<Fintype.card K)
    (hB:Q 0+Q 2≠0)(h2:(2:K)≠0)(hA:Q 1+Q 3≠0∨Q 0-Q 2≠0)
    (hC:Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0):
    ∃ a:K,let W:=secondW Q a 1
      a^2+(Q 1+Q 4)*(Q 0+Q 2)≠0∧V W≠0∧(Y W≠0∨Z W≠0):=by
  let d:=dP (Q 0+Q 2) (Q 1+Q 4)
  let v:=vP (Q 0+Q 2) (Q 1+Q 4) (Q 1+Q 3) (Q 0-Q 2) (Q 4+Q 3)
  have hd:d≠0:=dp_nonzero _ _
  have hv:v≠0:=second_V_nonzero Q hB hA
  have hdc:d.natDegree≤2:=dp_degree _ _
  have hvc:v.natDegree≤2:=vp_degree _ _ _ _ _
  obtain ⟨f,hf,hfc,HF⟩:∃ f:K[X],f≠0∧f.natDegree≤2∧(f=yRawP Q∨f=zRawP Q):=by
    rcases Y_or_Z_nonzero Q hB h2 hC with hy|hz
    · exact ⟨yRawP Q,hy,yp_degree Q,Or.inl rfl⟩
    · exact ⟨zRawP Q,hz,zp_degree Q,Or.inr rfl⟩
  have hdeg:(d*v*f).natDegree≤6:=le_trans natDegree_mul_le
    (by have H:(d*v).natDegree≤d.natDegree+v.natDegree:=natDegree_mul_le;omega)
  obtain ⟨a,ha⟩:=Polynomial.exists_eval_ne_zero_of_natDegree_lt_card (d*v*f)
    (mul_ne_zero (mul_ne_zero hd hv) hf) (by rw [Cardinal.mk_fintype];exact_mod_cast (lt_of_le_of_lt hdeg hcard))
  simp only [eval_mul] at ha
  have hD:eval a d≠0:=fun E=>ha (by rw [E,zero_mul,zero_mul])
  have hV:eval a v≠0:=fun E=>ha (by rw [E,mul_zero,zero_mul])
  have hF:eval a f≠0:=fun E=>ha (by rw [E,mul_zero])
  obtain ⟨_,E,Y,Z⟩:=actual_second_eval Q a
  refine ⟨a,?_,E ▸ hV,?_⟩
  · simpa [d,dP,mul_one] using hD
  · rcases HF with rfl|rfl
    · exact Or.inl (Y ▸ hF)
    · exact Or.inr (Z ▸ hF)
#print axioms second_box
end
end D5AtlasRawSecondBox

