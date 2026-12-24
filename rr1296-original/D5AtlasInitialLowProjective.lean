import D5AtlasInitialBadPolynomial
namespace D5AtlasInitialLowProjective
open D5AtlasInitialBadShape D5AtlasRawGeneratorDim D5AtlasRawInitialActual
open Polynomial AlgebraicIndependent
open scoped Cardinal
set_option maxHeartbeats 1000000
variable {K:Type}[Field K][CharZero K]
theorem pow_extend (L:IntermediateField ℚ K)(z:K)(n:ℕ)(hn:n≠0)(hz:z^n∈L):
    ∃ E:IntermediateField ℚ K,Algebra.trdeg ℚ E=Algebra.trdeg ℚ L∧L≤E∧z∈E:=by
  let a:L:=⟨z^n,hz⟩
  have hInt:IsIntegral L z:=by
    refine ⟨Polynomial.X^n-Polynomial.C a,monic_X_pow_sub_C a hn,?_⟩
    simp [a]
  let F:=IntermediateField.adjoin L ({z}:Set K)
  let E:=F.restrictScalars ℚ
  letI :FiniteDimensional L F:=IntermediateField.adjoin.finiteDimensional hInt
  letI :Algebra.IsAlgebraic L F:=Algebra.IsAlgebraic.of_finite L F
  refine ⟨E,?_,?_,?_⟩
  · change Algebra.trdeg ℚ F=Algebra.trdeg ℚ L
    have T:=trdeg_add_eq ℚ L (A:=F)
    have hzero:Algebra.trdeg L F=0:=trdeg_eq_zero
    rw [hzero,add_zero] at T
    exact T.symm
  · intro x hx
    exact F.algebraMap_mem ⟨x,hx⟩
  · change z∈F
    exact IntermediateField.subset_adjoin L ({z}:Set K) (Set.mem_singleton z)

def Low (Q:Fin 5→K):Prop:=
    ∃ s:K,s≠0∧∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤1∧∀ i,Q i/s∈L

theorem pair_low (Q:Fin 5→K)(hQ:∃ i,Q i≠0)(hC:cube Q=0)(h:pairShape Q):Low Q:=by
  have hnon:Q 0≠0∨Q 2≠0:=by
    by_contra! H
    obtain ⟨h1,h3⟩:=h
    have H1:Q 1=0:=by rcases h1 with h1|h1 <;> rw [h1,H.1] <;> simp
    have H3:Q 3=0:=by rcases h3 with h3|h3 <;> rw [h3,H.2] <;> simp
    have H4:Q 4=0:=by
      simp [cube,H.1,H.2,H1,H3] at hC
      exact hC
    obtain ⟨i,hi⟩:=hQ
    fin_cases i
    · exact hi H.1
    · exact hi H1
    · exact hi H.2
    · exact hi H3
    · exact hi H4
  obtain ⟨s,hs,t,ht⟩:∃ s:K,s≠0∧∃ t:K,(Q 0/s=1∧Q 2/s=t)∨(Q 0/s=t∧Q 2/s=1):=by
    rcases hnon with h0|h2
    · exact ⟨Q 0,h0,Q 2/Q 0,Or.inl ⟨div_self h0,rfl⟩⟩
    · exact ⟨Q 2,h2,Q 0/Q 2,Or.inr ⟨rfl,div_self h2⟩⟩
  obtain ⟨L,hL,hconst,hT⟩:=constants_plus (![t]:Fin 1→K)
  have htL:t∈L:=hT 0
  have h0:Q 0/s∈L:=by rcases ht with H|H <;> rw [H.1];exact L.one_mem;exact htL
  have h2:Q 2/s∈L:=by rcases ht with H|H <;> rw [H.2];exact htL;exact L.one_mem
  obtain ⟨h1,h3⟩:=h
  have h1L:Q 1/s∈L:=by rcases h1 with E|E;rw [E];exact h0;rw [E,neg_div];exact L.neg_mem h0
  have h3L:Q 3/s∈L:=by rcases h3 with E|E;rw [E];exact h2;rw [E,neg_div];exact L.neg_mem h2
  let W:Fin 5→K:=fun i=>Q i/s
  have H: cube W=0:=by
    have E:=cubic_scale Q s⁻¹
    rw [hC,mul_zero] at E
    simpa [W,div_eq_mul_inv,mul_comm] using E
  have H4:W 4^3= -(W 0^3+W 1^3+W 2^3+W 3^3):=by unfold cube at H;linear_combination H
  have hz:W 4^3∈L:=by
    rw [H4]
    change -( (Q 0/s)^3+(Q 1/s)^3+(Q 2/s)^3+(Q 3/s)^3)∈L
    exact L.neg_mem (L.add_mem (L.add_mem (L.add_mem (pow_mem h0 3) (pow_mem h1L 3)) (pow_mem h2 3)) (pow_mem h3L 3))
  obtain ⟨E,hE,hLE,h4⟩:=pow_extend L (W 4) 3 (by decide) hz
  refine ⟨s,hs,E,hE.le.trans hL,?_⟩
  intro i
  fin_cases i
  · exact hLE h0
  · exact hLE h1L
  · exact hLE h2
  · exact hLE h3L
  · exact h4

theorem cross_low (Q:Fin 5→K)(hQ:∃ i,Q i≠0)(hC:cube Q=0)(h:crossShape Q):Low Q:=by
  let S:Fin 5→K:=![Q 0,Q 3,Q 1,Q 2,Q 4]
  have hS:pairShape S:=⟨Or.inr h.2,Or.inr h.1⟩
  have hc:cube S=0:=by unfold cube at hC; simp [cube,S];linear_combination hC
  have hn:∃ i,S i≠0:=by
    obtain ⟨i,hi⟩:=hQ
    fin_cases i
    · exact ⟨0,hi⟩
    · exact ⟨2,hi⟩
    · exact ⟨3,hi⟩
    · exact ⟨1,hi⟩
    · exact ⟨4,hi⟩
  obtain ⟨s,hs,L,hL,H⟩:=pair_low S hn hc hS
  refine ⟨s,hs,L,hL,?_⟩
  intro i
  fin_cases i
  · exact H 0
  · exact H 2
  · exact H 3
  · exact H 1
  · exact H 4
theorem bad_low (Q:Fin 5→K)(hQ:∃ i,Q i≠0)(hC:cube Q=0)(h:E1 Q∨E2 Q∨E3 Q):Low Q:=by
  rcases classify Q h with h|h
  · exact pair_low Q hQ hC h
  · exact cross_low Q hQ hC h
#print axioms pow_extend
#print axioms pair_low
#print axioms cross_low
#print axioms bad_low
end D5AtlasInitialLowProjective




