import D5RaySecondGuardSelect
import D5AtlasRawLocalFirst
namespace D5AtlasRawSecondZGuard
open Polynomial D5RaySecondGuardSelect D5RaySecondAvoidPolynomial D5RaySecondAvoid D5RayMove D5AtlasRawAxes D5AtlasRawLocalFirst
/-- The same raw first move retains the singleton when D1≠0. -/
theorem first_Z {R:Type*}[CommRing R](P:Fin 5→R)(a b:R):
    rawFirst P a b 4=rawD P a b*P 4:=by
  simp [rawFirst,D5RayFirstGCDBox.Yscaled,rawD]
/-- Second global selector already accepts any finite forbidden slopes.
    Add the genuine singleton-zero polynomial, whose evaluation at the
    axis is the SAME nonzero Q4. Also retain every old guard. -/
theorem finite_bad_ratios_with_Z (Q:Fin 5→ℚ)
    (hB:Q 0+Q 2≠0)(hA:Q 1+Q 3≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0)
    (hz:Q 4≠0):
    ∃ bad:Finset ℚ,∀ a k:ℚ,a≠0→k/a∉bad→
      let W:=secondW Q a k
      a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2≠0∧finalV W≠0∧finalU W+finalV W≠0∧finalNormGuard W≠0∧W 4≠0:=by
  obtain ⟨bad,H⟩:=finite_bad_ratios Q hB hA hv hK
  let F:=WP Q 4
  have EF(t:ℚ):F.eval t=secondW Q 1 t 4:=by
    have E:=congrFun (eval_WP (K:=ℚ) Q t) 4
    simpa only [F,eval₂_id,Algebra.algebraMap_self,RingHom.id_apply] using E
  have hF:F≠0:=by
    intro E
    apply hz
    have HH:=EF 0
    rw [E,eval_zero,second_axis] at HH
    exact HH.symm
  refine ⟨bad∪F.roots.toFinset,?_⟩
  intro a k ha hbad
  have hOld:k/a∉bad:=fun E=>hbad (Finset.mem_union_left _ E)
  have hNew:F.eval (k/a)≠0:=by
    intro E
    apply hbad
    exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hF).mpr E))
  have E0:=H a k ha hOld
  refine ⟨E0.1,E0.2.1,E0.2.2.1,E0.2.2.2,?_⟩
  have E:secondW Q a k=fun i=>a^2*secondW Q 1 (k/a) i:=by
    have HH:=second_center_scale Q a 1 (k/a)
    rw [mul_one,mul_comm a (k/a),div_mul_cancel₀ _ ha] at HH
    exact HH
  rw [E]
  change a^2*secondW Q 1 (k/a) 4≠0
  exact mul_ne_zero (pow_ne_zero _ ha) (EF (k/a) ▸ hNew)
#print axioms first_Z
#print axioms finite_bad_ratios_with_Z
end D5AtlasRawSecondZGuard

