import D5ActualCubicFactors
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.Module.Submodule.Pointwise
open scoped Pointwise
namespace D5FiniteFreeAdic
variable {R M ι:Type*}[CommRing R][AddCommGroup M][Module R M]

/-- Exact coordinate criterion for a principal ideal power. -/
theorem coordinate_modEq (e:M≃ₗ[R](ι→R))(q:R)(x y:M):
    x ≡ y [SMOD (Ideal.span {q} • ⊤ : Submodule R M)] ↔
    ∀ i, e x i ≡ e y i [SMOD (Ideal.span {q} • ⊤ : Submodule R R)] :=by
  simp only [SModEq.sub_mem,Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists,Submodule.mem_top,true_and]
  constructor
  · rintro ⟨z,hz⟩ i
    refine ⟨e z i,?_⟩
    have H:=congrArg (fun v:M=>e v i) hz
    simpa using H
  · intro h
    choose z hz using h
    refine ⟨e.symm z,?_⟩
    apply e.injective
    ext i
    simpa using hz i

/-- Completeness and Hausdorffness in the actual coefficient basis.
    The principal generator may be a nonunit and need not be nonzero. -/
theorem coordinate_complete (e:M≃ₗ[R](ι→R))(q:R)
    [IsAdicComplete (Ideal.span {q}) R]:
    IsAdicComplete (Ideal.span {q}) M :=by
  rw [isAdicComplete_iff]
  constructor
  · rw [isHausdorff_iff]
    intro x hx
    apply e.injective
    ext i
    rw [map_zero,Pi.zero_apply]
    apply IsHausdorff.haus (inferInstance : IsHausdorff (Ideal.span {q}) R)
    intro n
    have H:=hx n
    rw [Ideal.span_singleton_pow] at H ⊢
    simpa using (coordinate_modEq e (q^n) x 0).mp H i
  · rw [isPrecomplete_iff]
    intro f hf
    have hc(i:ι):∀ {m n:ℕ},m≤n →
        e (f m) i ≡ e (f n) i [SMOD ((Ideal.span {q})^m • ⊤:Submodule R R)]:=by
      intro m n hmn
      have H:=hf hmn
      rw [Ideal.span_singleton_pow] at H ⊢
      exact (coordinate_modEq e (q^m) (f m) (f n)).mp H i
    have hex(i:ι):∃ L:R,∀ n,e (f n) i ≡ L [SMOD ((Ideal.span {q})^n • ⊤:Submodule R R)]:=
      IsPrecomplete.prec (inferInstance : IsPrecomplete (Ideal.span {q}) R) (hc i)
    choose L hL using hex
    refine ⟨e.symm L,?_⟩
    intro n
    rw [Ideal.span_singleton_pow]
    apply (coordinate_modEq e (q^n) (f n) (e.symm L)).2
    intro i
    have H:=hL i n
    rw [Ideal.span_singleton_pow] at H
    simpa using H

/-- Actual monic polynomial quotient, not a hypothetical algebraic
    completion. The basis is the actual AdjoinRoot power basis. -/
theorem padic_adjoinRoot_henselian {p:ℕ}[Fact p.Prime]
    (f:Polynomial ℤ_[p])(hm:f.Monic):
    HenselianRing (AdjoinRoot f)
      ((IsLocalRing.maximalIdeal ℤ_[p]).map (AdjoinRoot.of f)) :=by
  let I:=IsLocalRing.maximalIdeal ℤ_[p]
  have H: IsAdicComplete I (AdjoinRoot f):=by
    let e:AdjoinRoot f≃ₗ[ℤ_[p]] (Fin f.natDegree→ℤ_[p]):=
      (AdjoinRoot.powerBasisAux' hm).equivFun
    have hi:I=Ideal.span {(p:ℤ_[p])}:=PadicInt.maximalIdeal_eq_span_p
    letI : IsAdicComplete (Ideal.span {(p:ℤ_[p])}) ℤ_[p] :=
      hi ▸ (inferInstance : IsAdicComplete I ℤ_[p])
    rw [hi]
    exact coordinate_complete e (p:ℤ_[p])
  have Hm:IsAdicComplete (I.map (AdjoinRoot.of f)) (AdjoinRoot f):=
    (IsAdicComplete.map_algebraMap_iff (I:=I) (M:=AdjoinRoot f) (S:=AdjoinRoot f)).2 H
  letI := Hm
  exact inferInstance

#print axioms coordinate_modEq
#print axioms coordinate_complete
#print axioms padic_adjoinRoot_henselian
end D5FiniteFreeAdic
