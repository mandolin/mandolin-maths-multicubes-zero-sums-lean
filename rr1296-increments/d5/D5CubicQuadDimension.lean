import D5CubicQuadProper
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Field
namespace D5CubicQuadDimension
open scoped BigOperators nonZeroDivisors
open MvPolynomial D5AffinePolynomial D5CubicQuadProper D5HyperplaneCubic D5NoPlaneDimension
variable {K:Type*} [Field K]

theorem height_ge_two_of_cubic_quad {σ:Type*} [Fintype σ]
    (f q:MvPolynomial σ K)(hf:Irreducible f)(hdeg:f.totalDegree=3)
    (hq:q.totalDegree≤2)(hq0:q≠0)
    (I:Ideal (MvPolynomial σ K))[I.IsPrime] (hfi:f∈I)(hqi:q∈I) :
    2≤I.height := by
  let J:Ideal (MvPolynomial σ K):=Ideal.span {f}
  have hJ:J.IsPrime:=(Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  letI:=hJ
  have hle:J≤I := Ideal.span_le.mpr (by
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hfi)
  have hne:J≠I := by
    intro H
    have hmem:q∈J := by rw [H]; exact hqi
    exact (degree3_not_divides_degree2 f q hdeg hq hq0) (Ideal.mem_span_singleton.mp hmem)
  have hlt:J<I:=lt_of_le_of_ne hle hne
  have h1:1≤J.height := Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hf.ne_zero)
  calc
    2 = (1:ℕ∞)+1 := by norm_num
    _≤J.height+1 := add_le_add_left h1 _
    _≤I.height := Ideal.height_add_one_le_of_lt_of_isPrime hlt

theorem add_two_le_four_implies_le_two (d:WithBot ℕ∞)(h:d+2≤4):d≤2 := by
  induction d using WithBot.recBotCoe with
  | bot=>simp
  | coe a=>
    change (↑(a+2):WithBot ℕ∞)≤↑(4:ℕ∞) at h
    have H:a+2≤4 := WithBot.coe_le_coe.mp h
    rw [show (4:ℕ∞)=2+2 by decide] at H
    exact WithBot.coe_le_coe.mpr ((ENat.add_le_add_iff_right (by decide : (2:ℕ∞)≠⊤)).mp H)

/-- A nonzero quadratic properly cuts an irreducible cubic in four
    affine parameters: exact coordinate-ring Krull dimension at most 2. -/
theorem cubic_quad_ringKrullDim_le_two
    (f q:MvPolynomial (Fin 4) K)(hf:Irreducible f)(hdeg:f.totalDegree=3)
    (hq:q.totalDegree≤2)(hq0:q≠0):
    ringKrullDim (MvPolynomial (Fin 4) K ⧸ Ideal.span ({f,q}:Set _))≤2 := by
  classical
  let R:=MvPolynomial (Fin 4) K
  let J:Ideal R:=Ideal.span {f}
  have hJ:J.IsPrime:=(Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  letI:=hJ
  let A:=R ⧸ J
  let r:A:=Ideal.Quotient.mk J q
  have hr0:r≠0 := by
    intro H
    have Hq:q∈J := Ideal.Quotient.eq_zero_iff_mem.mp H
    exact (degree3_not_divides_degree2 f q hdeg hq hq0) (Ideal.mem_span_singleton.mp Hq)
  let B:=A ⧸ Ideal.span ({r}:Set A)
  have h1:ringKrullDim A+1≤ringKrullDim R :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hf.ne_zero)
  have h2:ringKrullDim B+1≤ringKrullDim A :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hr0)
  have hR:ringKrullDim R=4 := by
    change ringKrullDim (MvPolynomial (Fin 4) K)=4
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]
    simp
  have hB:ringKrullDim B+2≤4 := calc
    _ = (ringKrullDim B+1)+1 := by rw [add_assoc]; norm_num
    _≤ringKrullDim A+1 := add_le_add_left h2 _
    _≤ringKrullDim R := h1
    _=4 := hR
  let I:Ideal R:=Ideal.span {f,q}
  have hJI:J≤I := Ideal.span_mono (by
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    simp)
  let φ:A→+*R⧸I := Ideal.Quotient.factor hJI
  have hφr:φ r=0 := by
    change Ideal.Quotient.factor hJI (Ideal.Quotient.mk J q)=0
    rw [Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hker:Ideal.span ({r}:Set A)≤RingHom.ker φ := Ideal.span_le.mpr (by
    intro z hz
    have H:z=r:=by simpa using hz
    subst z
    exact RingHom.mem_ker.mpr hφr)
  have hker0:∀a∈Ideal.span ({r}:Set A),φ a=0 := fun a ha=>RingHom.mem_ker.mp (hker ha)
  let ψ:B→+*R⧸I:=Ideal.Quotient.lift _ φ hker0
  have hs:Function.Surjective ψ := by
    intro z
    obtain ⟨a,ha⟩:=Ideal.Quotient.factor_surjective hJI z
    refine ⟨Ideal.Quotient.mk _ a,?_⟩
    change (Ideal.Quotient.lift _ φ hker0) (Ideal.Quotient.mk _ a)=z
    rw [Ideal.Quotient.lift_mk]
    exact ha
  have hdim:ringKrullDim (R⧸I)≤ringKrullDim B := ringKrullDim_le_of_surjective ψ hs
  exact (hdim.trans (add_two_le_four_implies_le_two _ hB))

variable [Infinite K] [IsAlgClosed K]
theorem actual_section_chart_dimension_le_two (I:V4 K→ₗ[K]V K)(P:V K)
    (hI:Function.Injective I)(L:V K→ₗ[K]K)(v:V K)
    (hR:LinearMap.range I=LinearMap.ker L)(hv:L v=1)
    (i j k:Fin 5)(hij:i≠j)(hik:i≠k)(hjk:j≠k)
    (hi:P i≠0)(hj:P j≠0)(hk:P k≠0)(h2:(2:K)≠0)(h6:(6:K)≠0):
    ringKrullDim (MvPolynomial (Fin 4) K ⧸ Ideal.span ({chartC I,chartQ I P}:Set _))≤2 :=
  cubic_quad_ringKrullDim_le_two (chartC I) (chartQ I P)
    (chartC_irreducible I hI h6) (chartC_degree I hI h6) (chartQ_degree I P)
    (chartQ_ne_zero I P L v hR hv i j k hij hik hjk hi hj hk h2)

#print axioms height_ge_two_of_cubic_quad
#print axioms add_two_le_four_implies_le_two
#print axioms cubic_quad_ringKrullDim_le_two
#print axioms actual_section_chart_dimension_le_two
end D5CubicQuadDimension
