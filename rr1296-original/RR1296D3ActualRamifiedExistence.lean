import RR1296D3ActualRamifiedSection
import Mathlib.RingTheory.PowerSeries.Substitution
namespace RR1296D3ActualRamifiedExistence
open PowerSeries
variable {K : Type*} [Field K] [CharZero K]
theorem exists_sixth_with_residue (c : K) (hc : c ≠ 0) (B : PowerSeries K)
    (hB : constantCoeff B = c^6) :
    ∃ Z : PowerSeries K, constantCoeff Z=c ∧ Z^6=B := by
  let P : PowerSeries K := (C c + X)^6- C (c^6)
  have hp0 : constantCoeff P=0 := by simp [P]
  have hp1 : coeff 1 P=6*c^5 := by
    simp [P,coeff_one_pow,PowerSeries.coeff_C]
  have hu : IsUnit (coeff 1 P) := by
    rw [hp1]
    exact (mul_ne_zero (by norm_num : (6:K)≠0) (pow_ne_zero _ hc)).isUnit
  let Q := P.substInvOfIsUnit hu
  have hQ : HasSubst Q := HasSubst.substInvOfIsUnit P hu
  let W := B - C (c^6)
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
    change (C c + Q.subst W)^6 - C (c^6) = B - C (c^6) at hcomp
    linear_combination hcomp
theorem actual_ramified_branch_exists (a : K) (ha : a^6=1) :
    ∃ S : PowerSeries K, constantCoeff S=a ∧ S^6-1=C (4:K)*X^3 := by
  have h0 : a≠0 := by intro H; rw [H] at ha; norm_num at ha
  obtain ⟨S,hs,hp⟩ := exists_sixth_with_residue a h0 (1+C (4:K)*X^3)
    (by simp [ha])
  exact ⟨S,hs,by rw [hp]; ring⟩
#print axioms actual_ramified_branch_exists
end RR1296D3ActualRamifiedExistence

