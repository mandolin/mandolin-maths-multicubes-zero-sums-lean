import RR1296D3PolynomialSupportGuards
import Mathlib.RingTheory.Polynomial.Resultant.Basic
namespace RR1296D3QuarticResultantGuards
open Polynomial Multicubes RR1296D3Bridge RR1296D3ActiveSupportConditions RR1296D3FullIndependentSupport RR1296D3QuarticSupportWitness
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem coprime_of_no_common_root (f g : K[X]) (H : ∀ a, f.eval a=0 → g.eval a≠0) : IsCoprime f g := by
  apply IsRelPrime.isCoprime
  intro p hf hg
  by_contra h
  have hd : p.degree ≠ 0 := fun e => h (Polynomial.isUnit_iff_degree_eq_zero.mpr e)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root p hd
  obtain ⟨f',rfl⟩ := hf
  obtain ⟨g',rfl⟩ := hg
  change p.eval a=0 at ha
  exact H a (by simp [ha]) (by simp [ha])
noncomputable def quarticGuard (u : K) (y : Fin 4 → K) (g : Fin 4) (q : ℕ) : K :=
  (rrVariableDivisor y g).resultant (quarticD u q)
theorem quarticGuard_coprime (u : K) (y : Fin 4 → K) (g : Fin 4) (q : ℕ)
    (H : quarticGuard u y g q≠0) (hf : rrVariableDivisor y g≠0) :
    IsCoprime (rrVariableDivisor y g) (quarticD u q) := by
  by_contra h
  exact H (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hf,h⟩)
theorem independent_quarticGuard_nonzero (u : K) (hu : u^3=2) (g : Fin 4) (q : ℕ) (hq : q=6 ∨ q=7) :
    quarticGuard u (yWitness (K:=K)) g q≠0 := by
  apply Polynomial.resultant_ne_zero
  apply coprime_of_no_common_root
  intro a h
  exact independent_active_avoids_actual_quartics u a hu g q hq h
#print axioms coprime_of_no_common_root
#print axioms quarticGuard_coprime
#print axioms independent_quarticGuard_nonzero
end RR1296D3QuarticResultantGuards

