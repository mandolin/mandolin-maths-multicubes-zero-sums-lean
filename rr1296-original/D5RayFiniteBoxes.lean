import D5RayMoveOther
import Mathlib.Algebra.Polynomial.Roots
namespace D5RayFiniteBoxes
open Polynomial
variable {K:Type*}[Field K] [Fintype K]

/-- Two nonzero degree≤2 binary forms on the chart k=1 avoid
    all their roots over a field of cardinal >4. -/
theorem two_quadratics_avoid (f g:Polynomial K)(hf:f≠0)(hg:g≠0)
    (hdf:f.natDegree≤2)(hdg:g.natDegree≤2)(hK:4<Fintype.card K):
    ∃ a:K,f.eval a≠0 ∧ g.eval a≠0:=by
  classical
  let S:Finset K:=f.roots.toFinset∪g.roots.toFinset
  have H:S.card≤4:=by
    refine (Finset.card_union_le _ _).trans ?_
    have hf' : f.roots.toFinset.card≤2:=(Multiset.toFinset_card_le _).trans ((card_roots' f).trans hdf)
    have hg' : g.roots.toFinset.card≤2:=(Multiset.toFinset_card_le _).trans ((card_roots' g).trans hdg)
    omega
  have Hs:S≠Finset.univ:=by intro E;rw [E,Finset.card_univ] at H;omega
  have ex:∃ a:K,a∉S:=by
    by_contra! H
    exact Hs (Finset.eq_univ_of_forall H)
  obtain ⟨a,ha⟩:=ex
  refine ⟨a,?_,?_⟩
  · intro E
    apply ha
    apply Finset.mem_union_left
    change a∈f.roots.toFinset
    rw [Multiset.mem_toFinset,mem_roots hf]
    exact E
  · intro E
    apply ha
    apply Finset.mem_union_right
    change a∈g.roots.toFinset
    rw [Multiset.mem_toFinset,mem_roots hg]
    exact E

/-- The three coefficients in the manuscript first preparation
    condition provide actual two nonzero quadratic forms at ℓ∈S
    when B is a unit. The original second move divided by B
    preserves the same projective center chart. -/
theorem second_box (B A v p q:K)(hB:B≠0)
    (hG:A≠0∨p≠0∨v*q≠0)(hK:4<Fintype.card K):
    ∃ a:K,a^2+v*B≠0 ∧ A*a^2-B*p*a+v*q*B≠0:=by
  let f:Polynomial K:=X^2+C (v*B)
  let g:Polynomial K:=C A*X^2-C (B*p)*X+C (v*q*B)
  have hf:f≠0:=by
    intro E
    have H:=congrArg (fun z:Polynomial K=>z.coeff 2) E
    simp [f] at H
  have hg:g≠0:=by
    intro E
    have h2:=congrArg (fun z:Polynomial K=>z.coeff 2) E
    have h1:=congrArg (fun z:Polynomial K=>z.coeff 1) E
    have h0:=congrArg (fun z:Polynomial K=>z.coeff 0) E
    simp [g,coeff_X_pow,coeff_C_mul,coeff_C] at h2 h1 h0
    rcases hG with H|H|H
    · exact H h2
    · exact H (h1.resolve_left hB)
    · exact H (mul_eq_zero.mpr (h0.resolve_right hB))
  have hdf:f.natDegree≤2:=by dsimp [f];compute_degree!
  have hdg:g.natDegree≤2:=by dsimp [g];compute_degree!
  obtain ⟨a,ha,hb⟩:=two_quadratics_avoid f g hf hg hdf hdg hK
  exact ⟨a,by simpa [f] using ha,by simpa [g] using hb⟩
#print axioms two_quadratics_avoid
#print axioms second_box
end D5RayFiniteBoxes
