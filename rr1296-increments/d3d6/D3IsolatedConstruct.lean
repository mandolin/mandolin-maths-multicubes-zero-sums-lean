import RR1296D3QuarticJets
import Mathlib.RingTheory.PowerSeries.Substitution

namespace RR1296D3Construct
open PowerSeries

theorem exists_cube_with_residue {K : Type*} [Field K] (c : K)
    (h3 : (3:K) ≠ 0) (hc : c ≠ 0) (B : PowerSeries K)
    (hB : constantCoeff B = c^3) :
    ∃ Z : PowerSeries K, constantCoeff Z = c ∧ Z^3 = B := by
  let P : PowerSeries K := (C c + X)^3 - C (c^3)
  have hp0 : constantCoeff P = 0 := by simp [P]
  have hp1 : coeff 1 P = 3*c^2 := by
    rw [show P = C (3*c^2)*X + C (3*c)*X^2 + X^3 by
      simp only [P, map_mul, map_pow, map_ofNat]; ring]
    have h2 : coeff 1 (X^2 : PowerSeries K) = 0 := by
      rw [PowerSeries.coeff_X_pow]; norm_num
    have h3' : coeff 1 (X^3 : PowerSeries K) = 0 := by
      rw [PowerSeries.coeff_X_pow]; norm_num
    simp [PowerSeries.coeff_one_mul, h2, h3']
  have hu : IsUnit (coeff 1 P) := by
    rw [hp1]; exact (mul_ne_zero h3 (pow_ne_zero _ hc)).isUnit
  let Q := P.substInvOfIsUnit hu
  have hQ : HasSubst Q := HasSubst.substInvOfIsUnit P hu
  let W := B - C (c^3)
  have hw0 : constantCoeff W = 0 := by simp [W,hB]
  have hW : HasSubst W := HasSubst.of_constantCoeff_zero' hw0
  have hinv : P.subst Q = X := P.subst_substInvOfIsUnit_right hp0 hu
  have hcomp : P.subst (Q.subst W) = W := by
    rw [← subst_comp_subst_apply hQ hW, hinv, subst_X hW]
  have hWQ : HasSubst (Q.subst W) := by
    simpa only [coe_substAlgHom] using (hQ.comp hW)
  refine ⟨C c + Q.subst W, ?_, ?_⟩
  · rw [map_add, constantCoeff_C]
    have hh := constantCoeff_subst_eq_zero (a:=W) hw0 Q (by simp [Q])
    rw [← PowerSeries.constantCoeff.eq_def] at hh
    rw [hh,add_zero]
  · simp only [P, subst_sub hWQ, subst_pow hWQ, subst_add hWQ,
      subst_X hWQ, subst_C] at hcomp
    change (C c + Q.subst W)^3 - C (c^3) = B - C (c^3) at hcomp
    linear_combination hcomp

open RR1296D3QuarticJets RR1296D3Bridge

theorem actual_curve_series_exists {K : Type*} [Field K] (a c : K)
    (h3 : (3 : K) ≠ 0) (h4 : (4 : K) ≠ 0) (hc : c ≠ 0)
    (ha : 4*c^3 = a^6-1) :
    ∃ Z : PowerSeries K, constantCoeff Z = c ∧ C (4:K)*Z^3 = localS a ^ 6-1 := by
  let B : PowerSeries K := C ((4:K)⁻¹)*(localS a ^ 6 - 1)
  have hB : constantCoeff B = c^3 := by
    simp only [B,map_mul,map_sub,map_pow,map_one,constantCoeff_C,localS_coeff_zero]
    rw [← ha, ← mul_assoc, inv_mul_cancel₀ h4, one_mul]
  obtain ⟨Z,hZ,hpow⟩ := exists_cube_with_residue c h3 hc B hB
  refine ⟨Z,hZ,?_⟩
  rw [hpow]
  simp [B, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h4]

theorem actual_quartic_family_exists {K : Type*} [Field K] (u : K) (g : Nat)
    (h3 : (3 : K) ≠ 0) (h4 : (4 : K) ≠ 0)
    (hz : ∀ a ∈ (quarticD u g).roots, (quarticZ u g).eval a ≠ 0)
    (hpts : ∀ a ∈ (quarticD u g).roots, 4*((quarticZ u g).eval a)^3 = a^6-1) :
    ∃ Zf : K → PowerSeries K,
      (∀ a ∈ (quarticD u g).roots, constantCoeff (Zf a) = (quarticZ u g).eval a) ∧
      (∀ a ∈ (quarticD u g).roots, C (4:K)*(Zf a)^3 = localS a ^ 6-1) := by
  classical
  have hex := fun a ha => actual_curve_series_exists a _ h3 h4 (hz a ha) (hpts a ha)
  choose Z hZ using hex
  refine ⟨fun a => if ha : a ∈ (quarticD u g).roots then Z a ha else 0, ?_, ?_⟩
  · intro a ha; simpa [ha] using (hZ a ha).1
  · intro a ha; simpa [ha] using (hZ a ha).2

open D3Isolated RR1296D3Quartic
open scoped Matrix

theorem actual_quartic_selected_with_constructed_series {K : Type*} [Field K]
    (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (g : Fin 9) (hg : g.val=6 ∨ g.val=7)
    (hlen : (rrChartRows b).length=rrRowCount (rrN b))
    (hs : (quarticD u g.val).Splits) (hn : (quarticD u g.val).roots.Nodup)
    (h6 : (6:K) ≠ 0) (h2 : (2:K) ≠ 0)
    (hz : ∀ a ∈ (quarticD u g.val).roots, (quarticZ u g.val).eval a ≠ 0)
    (hpts : ∀ a ∈ (quarticD u g.val).roots, 4*((quarticZ u g.val).eval a)^3 = a^6-1) :
    ∃ Zf : K → PowerSeries K,
      (∀ a ∈ (quarticD u g.val).roots, constantCoeff (Zf a)=(quarticZ u g.val).eval a) ∧
      (∀ a ∈ (quarticD u g.val).roots, C (4:K)*(Zf a)^3 = localS a ^ 6-1) ∧
      ∃ r : Fin (qOrder b g.val) → Fin 4 → Fin (rrRowCount (rrN b)),
       (∀ k h, (rrChartRows b).getD (r k h).val (0,0) = (g.val,4*k.val+h.val)) ∧
       ((∀ k h, (rrChartMatrix u i x y b *ᵥ v) (r k h)=0) ↔
        ∀ a ∈ (quarticD u g.val).roots,
         (X : PowerSeries K)^(qOrder b g.val) ∣ fullFormalSection b v a (Zf a)) := by
  have h3 : (3:K) ≠ 0 := by
    rw [show (6:K)=2*3 by norm_num] at h6
    exact fun h => h6 (by rw [h,mul_zero])
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K)=2*2 by norm_num]
    exact mul_ne_zero h2 h2
  obtain ⟨Zf,hZ,hc⟩ := actual_quartic_family_exists u g.val h3 h4 hz hpts
  exact ⟨Zf,hZ,hc,actual_quartic_selected_formal_vanishing u i x y b v g hg hlen hs hn h6 h2 Zf hz hZ hc⟩

end RR1296D3Construct
#print axioms RR1296D3Construct.actual_quartic_selected_with_constructed_series
#print axioms RR1296D3Construct.actual_curve_series_exists
#print axioms RR1296D3Construct.actual_quartic_family_exists
#print axioms RR1296D3Construct.exists_cube_with_residue






