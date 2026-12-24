import D5RaySecondAvoidPolynomial
namespace D5RaySecondGuardSelect
open Polynomial D5RaySecondAvoidPolynomial D5RaySecondAvoid D5RayMove
noncomputable section

theorem finite_bad_ratios (Q:Fin 5→ℚ)
    (hB:Q 0+Q 2≠0)(hA:Q 1+Q 3≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0):
    ∃ bad:Finset ℚ,∀ a b:ℚ,a≠0→b/a∉bad→
      let W:=secondW Q a b
      a^2+(Q 1+Q 4)*(Q 0+Q 2)*b^2≠0∧finalV W≠0∧finalU W+finalV W≠0∧finalNormGuard W≠0:=by
  let P:=WP Q
  let R:=DP Q*VP P*SumP P*NormP P
  have hR:R≠0:=actual_nonzero_guard Q hB hA hv hK
  refine ⟨R.roots.toFinset,?_⟩
  intro a b ha hb
  let t:=b/a
  have H:R.eval t≠0:=by
    intro E
    exact hb (Multiset.mem_toFinset.mpr ((mem_roots hR).mpr E))
  have HD:(DP Q).eval t≠0:=by intro E;apply H;simp [R,E]
  let W0:=secondW Q 1 t
  have hP (i:Fin 5):eval t (P i)=W0 i:=by
    have E:=congrFun (eval_WP (K:=ℚ) Q t) i
    simpa only [P,W0,eval₂_id,Algebra.algebraMap_self,RingHom.id_apply] using E
  have HV:finalV W0≠0:=by
    intro E
    apply H
    unfold finalV at E
    simp only [R,eval_mul,VP,eval_add,hP,E,mul_zero,zero_mul]
  have HS:finalU W0+finalV W0≠0:=by
    intro E
    apply H
    unfold finalU finalV at E
    simp only [R,eval_mul,SumP,UP,VP,eval_add,hP,E,mul_zero,zero_mul]
  have HN:finalNormGuard W0≠0:=by
    intro E
    apply H
    have EE:eval t (NormP P)=0:=by
      unfold finalNormGuard finalU finalV at E
      simp only [NormP,UP,VP,eval_add,eval_mul,eval_pow,hP]
      simpa using E
    simp only [R,eval_mul,EE,mul_zero]
  have ED:a^2+(Q 1+Q 4)*(Q 0+Q 2)*b^2=a^2*eval t (DP Q):=by
    simp only [DP,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_one,t]
    field_simp
    <;> ring
  let W:=secondW Q a b
  have EW (i:Fin 5):W i=a^2*W0 i:=by
    fin_cases i <;> simp [W,W0,secondW,t] <;> field_simp <;> ring
  have UV:finalU W=a^2*finalU W0:=by unfold finalU;rw [EW,EW,←mul_add]
  have VV:finalV W=a^2*finalV W0:=by unfold finalV;rw [EW,EW,←mul_add]
  refine ⟨?_,?_,?_,?_⟩
  · rw [ED];exact mul_ne_zero (pow_ne_zero _ ha) HD
  · change finalV W≠0;rw [VV];exact mul_ne_zero (pow_ne_zero _ ha) HV
  · change finalU W+finalV W≠0;rw [UV,VV,←mul_add];exact mul_ne_zero (pow_ne_zero _ ha) HS
  · have E:finalNormGuard W=a^6*finalNormGuard W0:=by unfold finalNormGuard;rw [UV,VV,EW];ring
    change finalNormGuard W≠0;rw [E];exact mul_ne_zero (pow_ne_zero _ ha) HN
#print axioms finite_bad_ratios
end
end D5RaySecondGuardSelect
