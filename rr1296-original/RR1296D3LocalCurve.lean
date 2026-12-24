import RR1296D3Bridge
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

namespace RR1296D3LocalCurve
open Multicubes RR1296D3Bridge
open scoped Matrix

/-- The explicit cofactor of S-A in S^6-A^6. -/
def sixthCofactor {R : Type*} [CommRing R] (S A : R) : R :=
  S^5 + A*S^4 + A^2*S^3 + A^3*S^2 + A^4*S + A^5

theorem sixth_factor {R : Type*} [CommRing R] (S A : R) :
    (S-A)*sixthCofactor S A = S^6-A^6 := by
  unfold sixthCofactor
  ring

/-- Local cancellation uses an actual unit, not cancellation by a merely nonzero factor. -/
theorem local_unit_factor_cancel {R : Type*} [CommRing R] (z S A : R)
    (hc : S^6-A^6 = 4*z^3) (hu : IsUnit (sixthCofactor S A)) :
    z^3 ∣ S-A := by
  let U := sixthCofactor S A
  have hf : (S-A)*U = 4*z^3 := (sixth_factor S A).trans hc
  obtain ⟨e,he⟩ := hu
  refine ⟨4 * (↑(e⁻¹) : R), ?_⟩
  calc
    S-A = ((S-A)*U) * (↑(e⁻¹) : R) := by
      rw [show U = (e : R) from he.symm, mul_assoc]
      simp
    _ = z^3 * (4 * (↑(e⁻¹) : R)) := by rw [hf]; ring

theorem formal_cofactor_unit {K : Type*} [Field K]
    (S : PowerSeries K) (a : K) (h0 : PowerSeries.constantCoeff S = a)
    (h6 : (6 : K) ≠ 0) (ha : a ≠ 0) :
    IsUnit (sixthCofactor S (PowerSeries.C a)) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  have h : PowerSeries.constantCoeff (sixthCofactor S (PowerSeries.C a)) =
      6*a^5 := by
    simp [sixthCofactor, h0]
    ring
  rw [h]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero h6 (pow_ne_zero _ ha))

/-- The curve equation in the formal z-chart and the point's residue determine
the third-order local truncation.  No jet assumption is postulated. -/
theorem formal_s_sub_order_three {K : Type*} [Field K]
    (S : PowerSeries K) (a : K) (h0 : PowerSeries.constantCoeff S = a)
    (ha : a^6 = 1) (h6 : (6 : K) ≠ 0)
    (hc : S^6 - 1 = 4*(PowerSeries.X : PowerSeries K)^3) :
    (PowerSeries.X : PowerSeries K)^3 ∣ S-PowerSeries.C a := by
  have hna : a ≠ 0 := by
    intro h
    rw [h] at ha
    norm_num at ha
  have hp : (PowerSeries.C a)^6 = 1 := by rw [← map_pow, ha, map_one]
  apply local_unit_factor_cancel _ _ _ _ (formal_cofactor_unit S a h0 h6 hna)
  rw [hp]
  exact hc

/-- Passing from the actual formal expansion to polynomial coefficients preserves
the third-order condition used by the already verified actual matrix bridge. -/
theorem trunc_order_three {K : Type*} [Field K] (S : PowerSeries K) (a : K)
    (h : (PowerSeries.X : PowerSeries K)^3 ∣ S-PowerSeries.C a) :
    (Polynomial.X : Polynomial K)^3 ∣ PowerSeries.trunc 3 S-Polynomial.C a := by
  have hC : PowerSeries.trunc 3 (PowerSeries.C a) = Polynomial.C a :=
    PowerSeries.trunc_C 2 a
  rw [← hC, ← PowerSeries.trunc_sub, Polynomial.X_pow_dvd_iff]
  intro k hk
  rw [PowerSeries.coeff_trunc, if_pos hk]
  exact (PowerSeries.X_pow_dvd_iff.mp h) k hk

theorem formal_neg_branch_actual_rows {K : Type*} [Field K]
    (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (S : PowerSeries K)
    (h0 : PowerSeries.constantCoeff S = -1)
    (h6 : (6 : K) ≠ 0)
    (hc : S^6 - 1 = 4*(PowerSeries.X : PowerSeries K)^3)
    (hlen : (rrChartRows b).length = rrRowCount (rrN b)) :
    ∃ r : Fin (b.2 0).val → Fin (rrRowCount (rrN b)),
      (∀ h, (rrChartRows b).getD (r h).val (0,0) = (4,h.val)) ∧
      ((∀ h, (rrChartMatrix u i x y b *ᵥ v) (r h) = 0) ↔
        (Polynomial.X : Polynomial K)^(b.2 0).val ∣
          branchNegLocalSection b v (PowerSeries.trunc 3 S)) := by
  have he : (-1 : K)^6 = 1 := by norm_num
  have ht := trunc_order_three S (-1) (formal_s_sub_order_three S (-1) h0 he h6 hc)
  exact branchNeg_full_selected u i x y b v _ ht hlen

/-- Both G6 residues satisfy the same local-coordinate result. The coefficient
comparison in the G6 two-dimensional residue algebra is separate. -/
theorem formal_g6_residue_order_three {K : Type*} [Field K]
    (S : PowerSeries K) (a : K) (h0 : PowerSeries.constantCoeff S = a)
    (hq : a^2+a+1=0) (h6 : (6 : K) ≠ 0)
    (hc : S^6 - 1 = 4*(PowerSeries.X : PowerSeries K)^3) :
    (PowerSeries.X : PowerSeries K)^3 ∣ S-PowerSeries.C a := by
  have he : a^3-1 = (a-1)*(a^2+a+1) := by ring
  rw [hq,mul_zero] at he
  have h3 : a^3=1 := sub_eq_zero.mp he
  have ha : a^6=1 := by rw [show (6:Nat) = 3*2 from rfl,pow_mul,h3,one_pow]
  exact formal_s_sub_order_three S a h0 ha h6 hc


open scoped BigOperators

/-- The actual chart coefficient vector evaluated in the (untruncated) formal z-model. -/
noncomputable def formalChartSection {K : Type*} [Field K] (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (S : PowerSeries K) : PowerSeries K :=
  ∑ j : Fin (rrColumnCount (rrN b)),
    PowerSeries.C (v j) * S^(pickedMonomial b j).1 * PowerSeries.X^(pickedMonomial b j).2

private theorem pow_difference_multiple {R : Type*} [CommRing R] (d f g : R)
    (hd : d ∣ f-g) (n : Nat) : d ∣ f^n-g^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show f^(n+1)-g^(n+1) = f*(f^n-g^n)+(f-g)*g^n by ring]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_of_dvd_left hd _)

theorem formalChartSection_congr {K : Type*} [Field K] (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (S A D : PowerSeries K)
    (hs : D ∣ S-A) :
    D ∣ formalChartSection b v S - formalChartSection b v A := by
  rw [formalChartSection, formalChartSection, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  obtain ⟨Q,hQ⟩ := pow_difference_multiple D S A hs (pickedMonomial b j).1
  refine ⟨PowerSeries.C (v j)*Q*PowerSeries.X^(pickedMonomial b j).2, ?_⟩
  calc
    _ = PowerSeries.C (v j)*(S^(pickedMonomial b j).1-A^(pickedMonomial b j).1)*PowerSeries.X^(pickedMonomial b j).2 := by ring
    _ = _ := by rw [hQ]; ring

theorem formalChartSection_at_neg {K : Type*} [Field K] (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) :
    formalChartSection b v (PowerSeries.C (-1)) = (branchNegSection b v : PowerSeries K) := by
  change formalChartSection b v (PowerSeries.C (-1)) =
    Polynomial.coeToPowerSeries.ringHom (branchNegSection b v)
  simp [formalChartSection, branchNegSection, map_sum, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C, Polynomial.coe_X, mul_assoc]

/-- The actual G5 rows characterize vanishing of the full formal section. In
particular, even the truncated-polynomial representation is no longer a user input. -/
theorem formal_neg_full_series_actual_rows {K : Type*} [Field K]
    (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (S : PowerSeries K)
    (h0 : PowerSeries.constantCoeff S = -1)
    (h6 : (6 : K) ≠ 0)
    (hc : S^6 - 1 = 4*(PowerSeries.X : PowerSeries K)^3)
    (hlen : (rrChartRows b).length = rrRowCount (rrN b)) :
    ∃ r : Fin (b.2 0).val → Fin (rrRowCount (rrN b)),
      (∀ h, (rrChartRows b).getD (r h).val (0,0) = (4,h.val)) ∧
      ((∀ h, (rrChartMatrix u i x y b *ᵥ v) (r h) = 0) ↔
        (PowerSeries.X : PowerSeries K)^(b.2 0).val ∣ formalChartSection b v S) := by
  let m := (b.2 0).val
  have hm3 : m ≤ 3 := Nat.le_of_lt (b.2 0).isLt
  have hmrow : m ≤ rrSelectedRows b ⟨4,by decide⟩ := by rw [branchNeg_selected_eq]
  obtain ⟨r,hr⟩ := branchNeg_rows_exist b hlen m hmrow
  refine ⟨r,hr,?_⟩
  have h3 := formal_s_sub_order_three S (-1) h0 (by norm_num) h6 hc
  have hd := formalChartSection_congr b v S _ _ h3
  rw [formalChartSection_at_neg] at hd
  have hm : (PowerSeries.X : PowerSeries K)^m ∣ formalChartSection b v S -
      (branchNegSection b v : PowerSeries K) :=
    dvd_trans (pow_dvd_pow _ hm3) hd
  have hcoeff :
      ((PowerSeries.X : PowerSeries K)^m ∣ (branchNegSection b v : PowerSeries K)) ↔
      (Polynomial.X : Polynomial K)^m ∣ branchNegSection b v := by
    simp only [PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff, Polynomial.coeff_coe]
  have hpart : (Polynomial.X : Polynomial K)^3 ∣ branchNegSection b v - branchNegSection b v := by simp
  refine (branchNeg_local_order u i x y b v m hm3 _ hpart r hr).trans (hcoeff.symm.trans ?_)
  constructor
  · intro h
    simpa only [sub_add_cancel] using dvd_add hm h
  · intro h
    simpa only [sub_sub_cancel] using dvd_sub h hm

end RR1296D3LocalCurve

#print axioms RR1296D3LocalCurve.local_unit_factor_cancel
#print axioms RR1296D3LocalCurve.formal_cofactor_unit
#print axioms RR1296D3LocalCurve.formal_s_sub_order_three
#print axioms RR1296D3LocalCurve.trunc_order_three
#print axioms RR1296D3LocalCurve.formal_neg_branch_actual_rows
#print axioms RR1296D3LocalCurve.formal_g6_residue_order_three
#print axioms RR1296D3LocalCurve.formal_neg_full_series_actual_rows

