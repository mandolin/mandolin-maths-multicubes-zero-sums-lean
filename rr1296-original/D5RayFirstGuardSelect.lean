import D5RayFirstAvoidPolynomial
import D5RayFirstGlobalSelect
namespace D5RayFirstGuardSelect
open Polynomial D5RayFirstAvoidPolynomial D5RayFirstAvoid D5RayMove D5RayFirstGlobalWitness
noncomputable section

theorem finite_bad_ratios (x y w l z:ℚ)
    (hu:x+y≠0)(hv:w+l≠0)(hs:(x+y)+(w+l)≠0)
    (hK:(x+y)*(x-y)^2+(w+l)*(w-l)^2≠0):
    ∃ bad:Finset ℚ,∀ a b:ℚ,a≠0→b/a∉bad→
      let Q:=firstQ x y w l z a b
      firstD x y w l a b≠0∧Q 0+Q 2≠0∧Q 1+Q 3≠0∧Q 1+Q 4≠0∧secondK Q≠0:=by
  let P:=QP x y w l z
  let R:=DP x y w l*BP P*AP P*vP P*KP P
  have hR:R≠0:=actual_nonzero_guard x y w l z hu hv hs hK
  refine ⟨R.roots.toFinset,?_⟩
  intro a b ha hb
  let t:=b/a
  have H:R.eval t≠0:=by
    intro E
    apply hb
    exact Multiset.mem_toFinset.mpr ((mem_roots hR).mpr E)
  have H':(DP x y w l).eval t ≠ 0:=by
    intro E
    apply H
    simp [R,E]
  have hP (i:Fin 5):eval t (P i)=firstQ x y w l z 1 t i:=by
    have E:=congrFun (eval_QP (K:=ℚ) x y w l z t) i
    simpa only [P,eval₂_id,Algebra.algebraMap_self,RingHom.id_apply] using E
  let Q0:=firstQ x y w l z 1 t
  have hP' (i:Fin 5):eval t (P i)=Q0 i:=hP i
  have HB:Q0 0+Q0 2≠0:=by
    intro E
    apply H
    simp only [R,eval_mul,BP,eval_add,hP',E,mul_zero,zero_mul]
  have HA:Q0 1+Q0 3≠0:=by
    intro E
    apply H
    simp only [R,eval_mul,AP,eval_add,hP',E,mul_zero,zero_mul]
  have Hv:Q0 1+Q0 4≠0:=by
    intro E
    apply H
    simp only [R,eval_mul,vP,eval_add,hP',E,mul_zero,zero_mul]
  have HK:secondK Q0≠0:=by
    intro E
    apply H
    have EE:eval t (KP P)=0:=by
      unfold secondK at E
      simpa only [KP,BP,vP,eval_add,eval_mul,eval_sub,eval_pow,hP'] using E
    simp only [R,eval_mul,EE,mul_zero]
  have ED:firstD x y w l a b=a^2*eval t (DP x y w l):=by
    simp only [firstD,DP,eval_add,eval_mul,eval_C,eval_pow,eval_X,t]
    field_simp
  let Q:=firstQ x y w l z a b
  have EQ (i:Fin 5):Q i=a^2*Q0 i:=by
    fin_cases i <;> simp [Q,Q0,firstQ,firstD,firstJ,t] <;> field_simp <;> ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [ED];exact mul_ne_zero (pow_ne_zero _ ha) H'
  · change Q 0+Q 2≠0;rw [EQ,EQ,←mul_add];exact mul_ne_zero (pow_ne_zero _ ha) HB
  · change Q 1+Q 3≠0;rw [EQ,EQ,←mul_add];exact mul_ne_zero (pow_ne_zero _ ha) HA
  · change Q 1+Q 4≠0;rw [EQ,EQ,←mul_add];exact mul_ne_zero (pow_ne_zero _ ha) Hv
  · have E:secondK Q=a^6*secondK Q0:=by unfold secondK;simp only [EQ];ring
    change secondK Q≠0;rw [E];exact mul_ne_zero (pow_ne_zero _ ha) HK
#print axioms finite_bad_ratios
end
end D5RayFirstGuardSelect
