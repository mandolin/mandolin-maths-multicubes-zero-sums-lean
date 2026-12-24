import D5CayleyEval
import Mathlib.Algebra.MvPolynomial.Equiv
namespace D5CayleyFiniteGrid
open MvPolynomial
variable {K:Type*}[Field K][Fintype K]

/-- Root-bound proof of deterministic finite-grid selection. No random
    testing, cardinal approximation, or degree-of-each-variable guess. -/
theorem finite_grid_nonzero (n:ℕ)(p:MvPolynomial (Fin n) K)(hp:p≠0)
    (hd:p.totalDegree<Fintype.card K):
    ∃ v:Fin n→K,MvPolynomial.eval v p≠0:=by
  induction n with
  | zero =>
    have HT:=p.eq_C_of_isEmpty
    refine ⟨fun _=>0,?_⟩
    rw [HT,eval_C]
    exact C_ne_zero.mp (HT ▸ hp)
  | succ n ih =>
    let q:=finSuccEquiv K n p
    have hq:q≠0:=EmbeddingLike.map_ne_zero_iff.2 hp
    let k:=q.natDegree
    let c:=q.leadingCoeff
    have hc:c≠0:=Polynomial.leadingCoeff_ne_zero.mpr hq
    have hcap:c.totalDegree+k≤p.totalDegree:=by
      exact totalDegree_coeff_finSuccEquiv_add_le p k hc
    obtain ⟨v,hv⟩:=ih c hc (lt_of_le_of_lt (by omega) hd)
    let qv:=q.map (MvPolynomial.eval v)
    have hdeg:qv.natDegree=k:=Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hv
    have hqv:qv≠0:=by
      intro h
      have Hc:=congrArg (fun q:Polynomial K=>q.coeff k) h
      simp only [qv,Polynomial.coeff_map,Polynomial.coeff_zero] at Hc
      exact hv Hc
    have hdegcard:qv.natDegree<Fintype.card K:=by rw [hdeg];omega
    obtain ⟨x,hx⟩:=Polynomial.exists_eval_ne_zero_of_natDegree_lt_card qv hqv
      (by rw [Cardinal.mk_fintype];exact_mod_cast hdegcard)
    refine ⟨Fin.cons x v,?_⟩
    rw [eval_eq_eval_mv_eval']
    exact hx

/-- The actual degree-18 Cayley bad polynomial, once shown nonzero,
    has a single simultaneous good L in the original finite field. -/
theorem actual_good_L (d A:K)(r s:D5CayleyDegree.Tri K)(hcard:18<Fintype.card K)
    (hNZ:
      let rP:D5CayleyDegree.Tri (MvPolynomial (Fin 3) K):=⟨C r.r,C r.a,C r.e⟩
      let sP:D5CayleyDegree.Tri (MvPolynomial (Fin 3) K):=⟨C s.r,C s.a,C s.e⟩
      let L:D5CayleyDegree.Tri (MvPolynomial (Fin 3) K):=⟨X 0,X 1,X 2⟩
      D5CayleyDegree.bad (C d) (C A) rP sP L≠0):
    ∃ L:D5CayleyDegree.Tri K,D5CayleyDegree.bad d A r s L≠0:=by
  obtain ⟨v,hv⟩:=finite_grid_nonzero 3 _ hNZ
    (lt_of_le_of_lt (D5CayleyDegree.actual_bad_degree d A r s) hcard)
  rw [D5CayleyEval.actual_bad_eval d A r s v] at hv
  exact ⟨⟨v 0,v 1,v 2⟩,hv⟩

#print axioms finite_grid_nonzero
#print axioms actual_good_L
end D5CayleyFiniteGrid
