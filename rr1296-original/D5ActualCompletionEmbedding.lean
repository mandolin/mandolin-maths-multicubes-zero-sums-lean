import Mathlib.NumberTheory.Padics.WithVal
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Topology.Algebra.UniformRing
namespace D5ActualCompletionEmbedding
open scoped NumberField Valued WithZero
open NumberField IsDedekindDomain HeightOneSpectrum Valuation WithZeroMulInt WithZero
open MonoidWithZeroHom.ValueGroup₀
noncomputable section

variable {K:Type*}[Field K][NumberField K]
variable (v:HeightOneSpectrum (𝓞 K))

local instance completionCharZero (v:HeightOneSpectrum (𝓞 K)) : CharZero (v.adicCompletion K) :=
  charZero_of_injective_ringHom (FinitePlace.embedding (K:=K) v).injective

/-- The unique rational prime below the actual finite place.
The residue characteristic comes from the actual ideal contraction. -/
def below (v:HeightOneSpectrum (𝓞 K)):ℕ :=
  Ideal.absNorm (Ideal.under ℤ v.asIdeal)

theorem below_prime : (below v).Prime := by
  letI : v.asIdeal.IsPrime := v.isPrime
  letI : NeZero v.asIdeal := ⟨by simpa only [Ideal.zero_eq_bot] using v.ne_bot⟩
  exact Nat.absNorm_under_prime v.asIdeal

theorem cast_mem_below (n:ℤ):
    (n:𝓞 K)∈v.asIdeal ↔ ((below v:ℕ):ℤ)∣n := by
  exact Int.cast_mem_ideal_iff

theorem below_mem : (below v:𝓞 K)∈v.asIdeal := by
  exact Int.absNorm_under_mem v.asIdeal

theorem norm_below_lt_one : ‖(below v:v.adicCompletion K)‖<1:=by
  have h:=(FinitePlace.norm_lt_one_iff_mem (K:=K) v (below v:𝓞 K)).2 (below_mem v)
  simpa only [map_natCast] using h

theorem norm_int_le (n:ℤ):‖(n:v.adicCompletion K)‖≤1:=by
  have h:=FinitePlace.norm_le_one (K:=K) v (n:𝓞 K)
  simpa only [map_intCast] using h

theorem norm_nat_eq_one (n:ℕ)(hn:¬below v∣n):
    ‖(n:v.adicCompletion K)‖=1:=by
  have H:(n:𝓞 K)∉v.asIdeal:=by
    rw [←Int.cast_natCast,cast_mem_below]
    exact fun h=>hn (Int.natCast_dvd_natCast.mp h)
  have h:=(FinitePlace.norm_eq_one_iff_notMem (K:=K) v (n:𝓞 K)).2 H
  simpa only [map_natCast] using h

/-- Actual rational unit ball, without ramification index or abstract
local embedding assumption. -/
theorem norm_rat_le_one (q:ℚ)(hq:¬below v∣q.den):
    ‖(q:v.adicCompletion K)‖≤1:=by
  have E:((q:ℚ):v.adicCompletion K)=
      (q.num:v.adicCompletion K)/(q.den:v.adicCompletion K):=by
    simpa using
      congrArg (Rat.castHom (v.adicCompletion K)) q.num_div_den.symm
  rw [E,norm_div,norm_nat_eq_one v q.den hq,div_one]
  exact norm_int_le v q.num

section Generic
variable (p:ℕ)[Fact p.Prime]
variable (F:Type*)[NormedField F][CharZero F]

/-- The rational map with p-adic domain topology (not the ordinary
Archimedean topology of Q). -/
def qWithValMap:WithVal (Rat.padicValuation p)→+*F :=
  (Rat.castHom F).comp (WithVal.equiv (Rat.padicValuation p)).toRingHom

/-- A unit-ball bound and one shrinking rational p power suffice for
continuity of the genuine rational ring map. -/
theorem qWithVal_continuous
    (hpF:‖(p:F)‖<1)
    (hball:∀ q:ℚ,Rat.padicValuation p q≤1→‖(q:F)‖≤1):
    Continuous (qWithValMap p F):=by
  let A:=WithVal (Rat.padicValuation p)
  let f:=qWithValMap p F
  have hp0: (p:ℚ)≠0:=by exact_mod_cast (Fact.out:Nat.Prime p).ne_zero
  refine (uniformContinuous_of_continuousAt_zero f ?_).continuous
  rw [ContinuousAt,map_zero,(Valued.hasBasis_nhds_zero _ _).tendsto_iff
    Metric.nhds_basis_ball]
  intro ε hε
  obtain ⟨N,hN⟩:=exists_pow_lt_of_lt_one hε hpF
  let z:A:=WithVal.toVal (Rat.padicValuation p) ((p:ℚ)^N)
  have hz:z≠0:=by
    intro H
    have E:=congrArg (WithVal.equiv (Rat.padicValuation p)) H
    exact (pow_ne_zero N hp0) (by simpa [z] using E)
  let w:Valuation A ℤᵐ⁰:=Valued.v
  let γ:=Units.mk0 (w.restrict z) (w.restrict.ne_zero_iff.mpr hz)
  refine ⟨γ,trivial,?_⟩
  intro x hx
  let q:ℚ:=WithVal.equiv (Rat.padicValuation p) x
  have hx':Rat.padicValuation p q<Rat.padicValuation p ((p:ℚ)^N):=by
    change w.restrict x<γ.val at hx
    simp only [γ,Units.val_mk0,Valuation.restrict_lt_iff_lt_embedding,
      Valuation.embedding_restrict] at hx
    change Rat.padicValuation p q<Rat.padicValuation p ((p:ℚ)^N) at hx
    exact hx
  have hpN:(p:ℚ)^N≠0:=pow_ne_zero N hp0
  have hvNZ:Rat.padicValuation p ((p:ℚ)^N)≠0:=
    (Valuation.ne_zero_iff _).2 hpN
  have hsmall:Rat.padicValuation p (q/(p:ℚ)^N)≤1:=by
    rw [map_div₀]
    exact (div_le_one₀ (zero_lt_iff.mpr hvNZ)).2 hx'.le
  have hQ:=hball (q/(p:ℚ)^N) hsmall
  have E:((q:ℚ):F)=((q/(p:ℚ)^N:ℚ):F)*(p:F)^N:=by
    have H:=congrArg (Rat.castHom F) (div_mul_cancel₀ q hpN).symm
    simpa using H
  change dist (f x) 0<ε
  rw [dist_zero_right]
  change ‖(q:F)‖<ε
  rw [E,norm_mul,norm_pow]
  calc
    _≤1*‖(p:F)‖^N:=mul_le_mul_of_nonneg_right hQ (pow_nonneg (norm_nonneg _) _)
    _<ε:=by simpa using hN

/-- Use the genuine p-adic completion equivalence already present in
the pinned Mathlib. This maps rational casts correctly as any field hom. -/
def extendPadic [CompleteSpace F]
    (hpF:‖(p:F)‖<1)
    (hball:∀ q:ℚ,Rat.padicValuation p q≤1→‖(q:F)‖≤1):
    ℚ_[p]→+*F :=
  (UniformSpace.Completion.extensionHom
    (qWithValMap p F) (qWithVal_continuous p F hpF hball)).comp
      (Padic.withValRingEquiv (p:=p)).symm.toRingHom
end Generic

/-- Actual canonical finite-place embedding, now with NO external
HasPadicEmbeddings/ramification-index premise. -/
def actualPadicEmbedding (v:HeightOneSpectrum (𝓞 K)):
    letI:Fact (below v).Prime:=⟨below_prime v⟩
    ℚ_[below v]→+*v.adicCompletion K := by
  letI:Fact (below v).Prime:=⟨below_prime v⟩
  apply extendPadic (below v) (v.adicCompletion K) (norm_below_lt_one v)
  intro q hq
  exact norm_rat_le_one v q (Rat.padicValuation_le_one_iff.mp hq)

theorem every_actual_finite_completion:
    ∀ v:HeightOneSpectrum (𝓞 K),∃ p:ℕ,∃ hp:p.Prime,
      letI:Fact p.Prime:=⟨hp⟩
      Nonempty (ℚ_[p]→+*v.adicCompletion K):=by
  intro v
  exact ⟨below v,below_prime v,⟨actualPadicEmbedding v⟩⟩

#print axioms below_prime
#print axioms cast_mem_below
#print axioms norm_below_lt_one
#print axioms norm_rat_le_one
#print axioms qWithVal_continuous
#print axioms extendPadic
#print axioms every_actual_finite_completion
end
end D5ActualCompletionEmbedding

