import D5FiniteFreeAdic
import Mathlib.NumberTheory.Padics.RingHoms
namespace D5PadicResidue
open Polynomial
variable {p:ℕ}[Fact p.Prime]

noncomputable abbrev J (f:Polynomial ℤ_[p]) := (IsLocalRing.maximalIdeal ℤ_[p]).map (AdjoinRoot.of f)

noncomputable def resE : (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq PadicInt.ker_toZMod.symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod))

theorem residue_eq_toZMod (x:ℤ_[p]):
    resE (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p]) x)=PadicInt.toZMod x:=by
  rfl

/-- Canonical quotient of actual p-adic AdjoinRoot at the extended p
    ideal is the same polynomial quotient over the original F_p. -/
noncomputable def reduceEquiv (f:Polynomial ℤ_[p]):
    (AdjoinRoot f ⧸ J f) ≃+* AdjoinRoot (f.map PadicInt.toZMod) := by
  let I:=IsLocalRing.maximalIdeal ℤ_[p]
  let q:=f.map (Ideal.Quotient.mk I)
  have hmap:q.map resE.toRingHom=f.map PadicInt.toZMod:=by
    unfold q
    rw [Polynomial.map_map]
    congr 1
  exact (AdjoinRoot.quotEquivQuotMap f I).toRingEquiv.trans
    (AdjoinRoot.mapRingEquiv resE q (f.map PadicInt.toZMod) (by change Associated (q.map resE.toRingHom) _; rw [hmap]))

theorem reduceEquiv_mk (f g:Polynomial ℤ_[p]):
    reduceEquiv f (Ideal.Quotient.mk (J f) (AdjoinRoot.mk f g)) =
      AdjoinRoot.mk (f.map PadicInt.toZMod) (g.map PadicInt.toZMod):=by
  let I:=IsLocalRing.maximalIdeal ℤ_[p]
  let q:=f.map (Ideal.Quotient.mk I)
  let e1 : (AdjoinRoot f ⧸ J f) ≃+* AdjoinRoot q :=
    (AdjoinRoot.quotEquivQuotMap f I).toRingEquiv
  have Heq:q.map resE.toRingHom=f.map PadicInt.toZMod:=by
    unfold q
    rw [Polynomial.map_map]
    congr 1
  let e2:=AdjoinRoot.mapRingEquiv resE q (f.map PadicInt.toZMod)
    (by change Associated (q.map resE.toRingHom) _; rw [Heq])
  change e2 (e1 (Ideal.Quotient.mk (J f) (AdjoinRoot.mk f g)))=_
  have H:e1 (Ideal.Quotient.mk (J f) (AdjoinRoot.mk f g))=
      AdjoinRoot.mk q (g.map (Ideal.Quotient.mk I)) :=
    AdjoinRoot.quotEquivQuotMap_apply_mk f g I
  rw [H]
  change AdjoinRoot.map resE.toRingHom q (f.map PadicInt.toZMod) (by rw [Heq]) (AdjoinRoot.mk q (g.map (Ideal.Quotient.mk I)))=_
  simp only [AdjoinRoot.map,AdjoinRoot.lift_mk]
  rw [←Polynomial.eval₂_map,Polynomial.map_map]
  change (g.map PadicInt.toZMod).eval₂ (AdjoinRoot.of _) (AdjoinRoot.root _) = _
  rw [←AdjoinRoot.algebraMap_eq,←aeval_def,AdjoinRoot.aeval_eq]

/-- From an actual residue unit square, lift a square in the original
    p-adic algebra. Completeness is obtained from its real monic basis. -/
theorem padic_square_lift (f:Polynomial ℤ_[p])(hm:f.Monic)
    (s:AdjoinRoot f)
    (h2:IsUnit (Ideal.Quotient.mk (J f) (2:AdjoinRoot f)))
    (h:∃ r:AdjoinRoot (f.map PadicInt.toZMod),IsUnit r ∧
       r^2=reduceEquiv f (Ideal.Quotient.mk (J f) s)):
    ∃ a:AdjoinRoot f,a^2=s ∧ IsUnit (Ideal.Quotient.mk (J f) a):=by
  letI:=D5FiniteFreeAdic.padic_adjoinRoot_henselian f hm
  obtain ⟨r,hu,hr⟩:=h
  obtain ⟨a₀,ha₀⟩:=Ideal.Quotient.mk_surjective ((reduceEquiv f).symm r)
  have H0:Ideal.Quotient.mk (J f) (a₀^2)=Ideal.Quotient.mk (J f) s:=by
    apply (reduceEquiv f).injective
    rw [map_pow,ha₀,map_pow,(reduceEquiv f).apply_symm_apply,hr]
  have Hu:IsUnit (Ideal.Quotient.mk (J f) a₀):=by
    rw [ha₀]
    exact hu.map (reduceEquiv f).symm.toRingHom
  obtain ⟨a,ha,hres⟩:=D5LocalHensel.square_lift (J f) s a₀ H0 h2 Hu
  exact ⟨a,ha,hres ▸ Hu⟩

#print axioms residue_eq_toZMod
#print axioms reduceEquiv
#print axioms reduceEquiv_mk
#print axioms padic_square_lift
end D5PadicResidue
