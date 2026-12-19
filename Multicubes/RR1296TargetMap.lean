import Multicubes.RR1296SixTerm
namespace Multicubes
variable {K : Type*} [CommRing K]
noncomputable def rrTargetEval (u i : K) : MvPolynomial (Fin 2) ℤ →+* K :=
  MvPolynomial.eval₂Hom (Int.castRingHom K) ![u,i]

theorem rrTarget_relations (u i : K) (hu : u^3 = 2) (hi : i^2 = -1) :
    rrRelations ≤ RingHom.ker (rrTargetEval u i) := by
  apply Ideal.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · change rrTargetEval u i _ = 0
    simp [rrTargetEval, hu]
  · change rrTargetEval u i _ = 0
    simp [rrTargetEval, hi]

noncomputable def rrTargetMap (u i : K) (hu : u^3 = 2) (hi : i^2 = -1) :
    RRIntegralRing →+* K :=
  Ideal.Quotient.lift rrRelations (rrTargetEval u i)
    (fun _ hx => rrTarget_relations u i hu hi hx)

theorem rrTargetMap_mk (u i : K) (hu : u^3 = 2) (hi : i^2 = -1)
    (p : MvPolynomial (Fin 2) ℤ) :
    rrTargetMap u i hu hi (Ideal.Quotient.mk rrRelations p) = rrTargetEval u i p := by
  rfl

theorem rrTargetMap_six (u i : K) (hu : u^3 = 2) (hi : i^2 = -1)
    (a : Fin 3 → Fin 2 → ℤ) :
    rrTargetMap u i hu hi (rrSixTerm a) =
      ∑ j : Fin 3, ∑ k : Fin 2, (a j k : K) * u ^ j.val * i ^ k.val := by
  simp [rrSixTerm, rrU, rrI, rrTargetMap_mk, rrTargetEval]
end Multicubes
