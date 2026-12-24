import RR1296D4AResidualGraph
import RR1296D3QuarticResultantGuards
namespace RR1296D4AResidualRecovery
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D4AActualSectionNorm RR1296D4AResidualGraph RR1296D3AllLabelFixedWitnesses RR1296D3QuarticResultantGuards
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem section_norm_root_exists (p : ActualAffine K) (s : K) (hn : (sectionNorm p).eval s=0) :
    ∃ z : K, z^3=rrBottom.eval s ∧ (normalEquiv p 0).eval s+(normalEquiv p 1).eval s*z+(normalEquiv p 2).eval s*z^2=0 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (rrBottom.eval s : K) (by decide : 0 < 3)
  obtain ⟨w,_,hw,_,_⟩ := quadratic_pair_exists (K:=K)
  have h3 : w^3=1 := by linear_combination (w-1)*hw
  have H := section_norm_eval_split p s z w hz hw
  rw [hn] at H
  rcases mul_eq_zero.mp H.symm with H1|H1
  · rcases mul_eq_zero.mp H1 with H2|H2
    · exact ⟨z,hz,H2⟩
    · exact ⟨w*z,by rw [mul_pow,h3,hz,one_mul],H2⟩
  · refine ⟨w^2*z,?_,H1⟩
    rw [mul_pow,show (w^2)^3=(w^3)^2 by ring,h3,hz]
    ring
theorem no_common_root_of_coprime (f g : K[X]) (h : IsCoprime f g) (s : K) (hf : f.eval s=0) :
    g.eval s≠0 := by
  intro hg
  obtain ⟨P,Q,hPQ⟩ := h
  have H := congrArg (Polynomial.eval s) hPQ
  simp [hf,hg] at H
theorem residual_graph_coprime (p : ActualAffine K) (E D : K[X]) (hN : sectionNorm p=E*D)
    (hE : IsCoprime D E) (hD' : IsCoprime D D.derivative) :
    IsCoprime D (sectionV p) := by
  apply coprime_of_no_common_root
  intro s hd
  have hn : (sectionNorm p).eval s=0 := by rw [hN,eval_mul,hd,mul_zero]
  obtain ⟨z,hz,h⟩ := section_norm_root_exists p s hn
  exact residual_V_nonzero p E D s z hN hd (no_common_root_of_coprime _ _ hE s hd)
    (no_common_root_of_coprime _ _ hD' s hd) hz h
theorem residual_graph_remainder (p : ActualAffine K) (E D : K[X]) (hN : sectionNorm p=E*D)
    (hE : IsCoprime D E) (hD' : IsCoprime D D.derivative) (hm : D.Monic) (hdegree : D.natDegree=9) :
    ∃ Y : K[X], Y.natDegree<9 ∧ D∣sectionV p*Y-sectionU p ∧
      ∀ s z : K, D.eval s=0 → z^3=rrBottom.eval s →
        (normalEquiv p 0).eval s+(normalEquiv p 1).eval s*z+(normalEquiv p 2).eval s*z^2=0 → Y.eval s=z := by
  have hc := residual_graph_coprime p E D hN hE hD'
  have hc' := hc
  obtain ⟨P,Q,hPQ⟩ := hc'
  let Y := (Q*sectionU p) %ₘ D
  have hY : D∣sectionV p*Y-sectionU p := by
    refine ⟨-(P*sectionU p+sectionV p*((Q*sectionU p)/ₘ D)),?_⟩
    unfold Y
    rw [modByMonic_eq_sub_mul_div]
    linear_combination sectionU p*hPQ
  refine ⟨Y,?_,hY,?_⟩
  · rw [← hdegree]
    apply natDegree_modByMonic_lt _ hm
    intro H
    rw [H,natDegree_one] at hdegree
    omega
  · intro s z hd hz h
    have hv := no_common_root_of_coprime _ _ hc s hd
    obtain ⟨W,hW⟩ := hY
    have E0 := congrArg (Polynomial.eval s) hW
    simp only [eval_sub,eval_mul,hd,zero_mul] at E0
    have H := section_graph_relation p s z hz h
    apply mul_left_cancel₀ hv
    exact (sub_eq_zero.mp E0).trans H.symm
#print axioms section_norm_root_exists
#print axioms residual_graph_coprime
#print axioms residual_graph_remainder
end RR1296D4AResidualRecovery

