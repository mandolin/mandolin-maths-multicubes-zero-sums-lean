import RR1296D3QuarticResultantGuards
namespace RR1296D3ClearedQuarticGuards
open Polynomial Multicubes RR1296D3Bridge RR1296D3ActiveSupportConditions RR1296D3FullIndependentSupport RR1296D3QuarticResultantGuards RR1296D3PolynomialSupportGuards
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def clearedActive (y : Fin 4 → K) (g : Fin 4) : K[X] :=
  if g=0 then X^3+C (y 0)
  else if g=1 then C (y 1)*X^3+1
  else if g=2 then X^6+C (2*y 2)*X^3+1
  else C (2+y 3)*X^6+C (2-y 3)
theorem clearedActive_eval_iff (y : Fin 4 → K) (g : Fin 4) (a : K)
    (hy : y 1≠0) (hp : 2+y 3≠0) :
    (clearedActive y g).eval a=0 ↔ (rrVariableDivisor y g).eval a=0 := by
  rw [actual_root_equations]
  fin_cases g <;> simp [clearedActive,delta]
  · constructor <;> intro h
    · field_simp [hy]
      linear_combination h
    · field_simp [hy] at h
      linear_combination h
  · constructor <;> intro h
    · field_simp [hp]
      linear_combination h
    · field_simp [hp] at h
      linear_combination h
noncomputable def clearedQuarticGuard (u : K) (y : Fin 4 → K) (g : Fin 4) (q : ℕ) : K :=
  (clearedActive y g).resultant (quarticD u q)
theorem clearedQuarticGuard_coprime (u : K) (y : Fin 4 → K) (g : Fin 4) (q : ℕ)
    (hy : y 1≠0) (hp : 2+y 3≠0) (H : clearedQuarticGuard u y g q≠0) (hq : quarticD u q≠0) :
    IsCoprime (rrVariableDivisor y g) (quarticD u q) := by
  have Hc : IsCoprime (clearedActive y g) (quarticD u q) := by
    by_contra h
    exact H (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inr hq,h⟩)
  apply coprime_of_no_common_root
  intro a ha hb
  have hc := (clearedActive_eval_iff y g a hy hp).mpr ha
  obtain ⟨P,Q,h⟩ := Hc
  have E := congrArg (Polynomial.eval a) h
  simp [hc,hb] at E
theorem independent_clearedQuarticGuard_nonzero (u : K) (hu : u^3=2) (g : Fin 4) (q : ℕ) (hq : q=6 ∨ q=7) :
    clearedQuarticGuard u (yWitness (K:=K)) g q≠0 := by
  apply Polynomial.resultant_ne_zero
  apply coprime_of_no_common_root
  intro a h
  apply RR1296D3QuarticSupportWitness.independent_active_avoids_actual_quartics u a hu g q hq
  apply (clearedActive_eval_iff _ _ _ (by change (3:K)≠0; norm_num) (by change (2:K)+5≠0; norm_num)).mp h
#print axioms clearedActive_eval_iff
#print axioms clearedQuarticGuard_coprime
#print axioms independent_clearedQuarticGuard_nonzero
end RR1296D3ClearedQuarticGuards
