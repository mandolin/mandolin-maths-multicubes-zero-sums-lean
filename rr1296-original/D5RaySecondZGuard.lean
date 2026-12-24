import D5RaySecondGuardSelect
namespace D5RaySecondZGuard
open Polynomial D5RayMove D5RaySecondAvoid D5RaySecondAvoidPolynomial D5RaySecondGuardSelect
noncomputable section

/-- Z was not required nonzero in original fivegood, but it can be
    imposed by the very same finite forbidden-slope selection,
    since a geometric root of D' has V≠0 and Z=-V. -/
theorem Z_poly_nonzero (Q:Fin 5→ℚ)
    (hB:Q 0+Q 2≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0):WP Q 4≠0:=by
  let K:=AlgebraicClosure ℚ
  let f:ℚ→+*K:=algebraMap ℚ K
  let q:Fin 5→K:=fun i=>f (Q i)
  have H (t:ℚ)(ht:t≠0):f t≠0:=fun h=>ht (f.injective (by simpa using h))
  have hB':q 0+q 2≠0:=by change f (Q 0)+f (Q 2)≠0;rw [←map_add];exact H _ hB
  have hv':q 1+q 4≠0:=by change f (Q 1)+f (Q 4)≠0;rw [←map_add];exact H _ hv
  have hK':(q 0+q 2)*(q 0-q 2)^2+(q 1+q 4)*(q 1-q 4)^2≠0:=by
    dsimp [q]
    rw [←map_add,←map_sub,←map_pow,←map_mul,←map_add,←map_sub,←map_pow,←map_mul,←map_add]
    exact H _ hK
  let v:K:=(q 1+q 4)*(q 0+q 2)
  have hvB:v≠0:=mul_ne_zero hv' hB'
  obtain ⟨d,hd⟩:=IsAlgClosed.exists_pow_nat_eq (-(1:K)/v) (n:=2) (by decide)
  have hD:(1:K)^2+v*d^2=0:=by rw [one_pow,hd,mul_comm v,div_mul_cancel₀ _ hvB];ring
  obtain ⟨_,hV,hZ⟩:=D5RayOldB.D_zero_ratio q 1 d hB' hv' hK' (Or.inl one_ne_zero) hD
  have hn:secondW q 1 d 4≠0:=by intro E;rw [E,zero_div] at hZ;norm_num at hZ
  intro E
  have EV:=congrFun (eval_WP (K:=K) Q d) 4
  change eval₂ f d (WP Q 4)=secondW q 1 d 4 at EV
  rw [E,eval₂_zero] at EV
  exact hn EV.symm

theorem finite_bad_ratios_Z (Q:Fin 5→ℚ)
    (hB:Q 0+Q 2≠0)(hA:Q 1+Q 3≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0):
    ∃ bad:Finset ℚ,∀ a b:ℚ,a≠0→b/a∉bad→
      let W:=secondW Q a b
      a^2+(Q 1+Q 4)*(Q 0+Q 2)*b^2≠0∧finalV W≠0∧finalU W+finalV W≠0∧finalNormGuard W≠0∧W 4≠0:=by
  obtain ⟨bad,H⟩:=finite_bad_ratios Q hB hA hv hK
  let Z:=WP Q 4
  have hZ:Z≠0:=Z_poly_nonzero Q hB hv hK
  refine ⟨bad∪Z.roots.toFinset,?_⟩
  intro a b ha hb
  have E1:b/a∉bad:=fun H=>hb (Finset.mem_union_left _ H)
  have E2:Z.eval (b/a)≠0:=by intro E;exact hb (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hZ).mpr E)))
  obtain ⟨hD,hV,hS,hN⟩:=H a b ha E1
  refine ⟨hD,hV,hS,hN,?_⟩
  have HZ:Z.eval (b/a)=secondW Q 1 (b/a) 4:=by
    have E:=congrFun (eval_WP (K:=ℚ) Q (b/a)) 4
    simpa only [Z,eval₂_id,Algebra.algebraMap_self,RingHom.id_apply] using E
  have E:secondW Q a b 4=a^2*secondW Q 1 (b/a) 4:=by simp [secondW];field_simp
  rw [E,←HZ]
  exact mul_ne_zero (pow_ne_zero _ ha) E2
#print axioms Z_poly_nonzero
#print axioms finite_bad_ratios_Z
end
end D5RaySecondZGuard
