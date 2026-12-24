import D5AtlasInitialPullback
namespace D5AtlasInitialPairHyperplane
open D5AtlasInitialLowProjective D5AtlasInitialPullback D5AtlasRawGeneratorDim D5AtlasRawInitialActual D5AtlasRawAxes
open scoped Cardinal
set_option maxHeartbeats 1000000
variable {K:Type}[Field K][CharZero K]
theorem cube_two_field (x y:K)(H:1+x^3+y^3=0):
    ∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤1∧x∈L∧y∈L:=by
  obtain ⟨L,hL,hC,hX⟩:=constants_plus (![x]:Fin 1→K)
  have hx:x∈L:=hX 0
  have Hy:y^3= -(1+x^3):=by linear_combination H
  have hy:y^3∈L:=by rw [Hy];exact L.neg_mem (L.add_mem L.one_mem (pow_mem hx _))
  obtain ⟨E,hE,hLE,hY⟩:=pow_extend L y 3 (by decide) hy
  exact ⟨E,hE.le.trans hL,hLE hx,hY⟩
theorem tri_low (a b c:K)(H:a^3+b^3+c^3=0)(h:a≠0∨b≠0∨c≠0):
    ∃ s:K,s≠0∧∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤1∧a/s∈L∧b/s∈L∧c/s∈L:=by
  rcases h with ha|hb|hc
  · have E:1+(b/a)^3+(c/a)^3=0:=by
      field_simp [ha];linear_combination H
    obtain ⟨L,hL,hB,hC⟩:=cube_two_field _ _ E
    exact ⟨a,ha,L,hL,by rw [div_self ha];exact L.one_mem,hB,hC⟩
  · have E:1+(a/b)^3+(c/b)^3=0:=by
      field_simp [hb];linear_combination H
    obtain ⟨L,hL,hA,hC⟩:=cube_two_field _ _ E
    exact ⟨b,hb,L,hL,hA,by rw [div_self hb];exact L.one_mem,hC⟩
  · have E:1+(a/c)^3+(b/c)^3=0:=by
      field_simp [hc];linear_combination H
    obtain ⟨L,hL,hA,hB⟩:=cube_two_field _ _ E
    exact ⟨c,hc,L,hL,hA,hB,by rw [div_self hc];exact L.one_mem⟩
/-- Actual divisor d0=0 and A0+A1=0 has projective dimension at most one:
the three remaining coordinates have cubic zero sum, and a² is fixed by
their two normalized ratios because P0+P1 is nonzero. -/
theorem hyperplane_low (P:Fin 5→ℚ)(A:Fin 5→K)(hA:∃ i,A i≠0)
    (hC:cube A=0)(h01:A 0+A 1=0)
    (hP:(algebraMap ℚ K (P 0))+(algebraMap ℚ K (P 1))≠0)
    (hd:polar A (fun i=>algebraMap ℚ K (P i))=0):Low A:=by
  have h1:A 1= -A 0:=by linear_combination h01
  have H3:A 2^3+A 3^3+A 4^3=0:=by
    unfold cube at hC
    rw [h1,neg_pow] at hC
    linear_combination hC
  let T:Fin 5→K:=fun i=>algebraMap ℚ K (P i)
  have HD:(T 0+T 1)*A 0^2+T 2*A 2^2+T 3*A 3^2+T 4*A 4^2=0:=by
    unfold polar at hd
    rw [h1,neg_sq] at hd
    change A 0^2*T 0+A 0^2*T 1+A 2^2*T 2+A 3^2*T 3+A 4^2*T 4=0 at hd
    linear_combination hd
  have hn:A 2≠0∨A 3≠0∨A 4≠0:=by
    by_contra! H
    simp only [H.1,H.2.1,H.2.2,zero_pow (by decide:2≠0),mul_zero,add_zero] at HD
    have h0:A 0=0:=by
      by_contra h0
      exact mul_ne_zero hP (pow_ne_zero _ h0) HD
    obtain ⟨i,hi⟩:=hA
    fin_cases i
    · exact hi h0
    · exact hi (by change A 1=0;rw [h1,h0,neg_zero])
    · exact hi H.1
    · exact hi H.2.1
    · exact hi H.2.2
  obtain ⟨s,hs,L,hL,h2,h3,h4⟩:=tri_low _ _ _ H3 hn
  have Eq:(A 0/s)^2= -(T 2*(A 2/s)^2+T 3*(A 3/s)^2+T 4*(A 4/s)^2)/(T 0+T 1):=by
    apply (eq_div_iff hP).2
    field_simp [hs]
    linear_combination HD
  have TP(i:Fin 5):T i∈L:=L.algebraMap_mem _
  have h0:(A 0/s)^2∈L:=by
    rw [Eq]
    exact L.div_mem (L.neg_mem (L.add_mem (L.add_mem (L.mul_mem (TP 2) (pow_mem h2 _)) (L.mul_mem (TP 3) (pow_mem h3 _))) (L.mul_mem (TP 4) (pow_mem h4 _)))) (L.add_mem (TP 0) (TP 1))
  obtain ⟨E,hE,hLE,hx⟩:=pow_extend L (A 0/s) 2 (by decide) h0
  refine ⟨s,hs,E,hE.le.trans hL,?_⟩
  intro i
  fin_cases i
  · exact hx
  · change A 1/s∈E;rw [h1,neg_div];exact E.neg_mem hx
  · exact hLE h2
  · exact hLE h3
  · exact hLE h4
theorem actual_seed_pair (P:Fin 5→ℚ)(c r w:K)(hc:c≠0)(hr:r≠0)
    (h01:Araw c r w 0+Araw c r w 1=0)
    (hP:(algebraMap ℚ K (P 0))+(algebraMap ℚ K (P 1))≠0)
    (hd:polar (Araw c r w) (fun i=>algebraMap ℚ K (P i))=0):
    ∃ E:IntermediateField ℚ K,Algebra.trdeg ℚ E≤1∧c∈E∧r∈E∧w∈E:=by
  let A:=Araw c r w
  have hn:∃ i,A i≠0:=by
    by_contra! H
    have J:A 0+A 3=12*c*r:=by simp [A,Araw,Sraw];ring
    rw [H 0,H 3,add_zero] at J
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc) hr J.symm
  obtain ⟨s,hs,L,hL,H⟩:=hyperplane_low P A hn (seed_cubic _ _ _) h01 hP hd
  let B:Fin 5→K:=fun i=>A i/s
  have HA:∀ i,Araw c r w i=s*B i:=by intro i;dsimp [B,A];field_simp
  obtain ⟨E,hE,hc',hr',hw'⟩:=seed_low L c r w s hc hr hs B H HA
  exact ⟨E,hE.le.trans hL,hc',hr',hw'⟩
#print axioms cube_two_field
#print axioms tri_low
#print axioms hyperplane_low
#print axioms actual_seed_pair
end D5AtlasInitialPairHyperplane



