import RR1296D3ActualPointStalk
import Mathlib.RingTheory.LocalRing.RingHom.Basic
namespace RR1296D3OpenChartGermOrder
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u
variable {R S : Type u} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
theorem equiv_mem_maximal_power (e : R ≃+* S) (n : ℕ) (x : R) :
    e x ∈ (IsLocalRing.maximalIdeal S)^n ↔ x ∈ (IsLocalRing.maximalIdeal R)^n := by
  rw [←IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective,←Ideal.map_pow]
  change x ∈ (((IsLocalRing.maximalIdeal R)^n).map e.toRingHom).comap e.toRingHom ↔ _
  rw [Ideal.comap_map_of_bijective e.toRingHom e.bijective]
variable (A : CommRingCat.{u}) {X : Scheme.{u}} (f : Spec A ⟶ X) [IsOpenImmersion f] (q : PrimeSpectrum A)
noncomputable def chartStalkIso : X.presheaf.stalk (f q) ≅ CommRingCat.of (Localization.AtPrime q.asIdeal) :=
  asIso (f.stalkMap q) ≪≫ Spec.stalkIso A q
noncomputable def chartGerm : A ⟶ X.presheaf.stalk (f q) :=
  (Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.germ ⊤ q trivial ≫ inv (f.stalkMap q)
theorem chartGerm_eq : chartGerm A f q = CommRingCat.ofHom (algebraMap A _) ≫ (chartStalkIso A f q).inv := by
  unfold chartGerm chartStalkIso
  rw [←Spec.algebraMap_stalkIso_inv_assoc]
  rfl
theorem chartGerm_image (x : A) : (chartStalkIso A f q).hom (chartGerm A f q x) = algebraMap A _ x := by
  have H := congrArg (fun g : A ⟶ X.presheaf.stalk (f q) => g ≫ (chartStalkIso A f q).hom) (chartGerm_eq A f q)
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id] at H
  exact congrArg (fun g : A ⟶ CommRingCat.of (Localization.AtPrime q.asIdeal) => g x) H
theorem chartGerm_mem_maximal_power (n : ℕ) (x : A) :
    chartGerm A f q x ∈ (IsLocalRing.maximalIdeal (X.presheaf.stalk (f q)))^n ↔
      algebraMap A (Localization.AtPrime q.asIdeal) x ∈ (IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal))^n := by
  let e := (chartStalkIso A f q).commRingCatIsoToRingEquiv
  have H := equiv_mem_maximal_power e n (chartGerm A f q x)
  change (chartStalkIso A f q).hom (chartGerm A f q x) ∈ _ ↔ _ at H
  rw [chartGerm_image] at H
  exact H.symm
#print axioms chartGerm_mem_maximal_power
end RR1296D3OpenChartGermOrder
