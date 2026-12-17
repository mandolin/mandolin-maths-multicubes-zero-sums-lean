import Multicubes.SevenStageCRT
namespace Multicubes
open Finset

theorem crtWeight_unit_choice (M : Fin 9 → ℤ)
    (h : ∀ i, IsCoprime (∏ s ∈ univ.erase i, M s) (M i)) :
    ∃ k : Fin 9 → ℤ, ∀ i, crtWeight M k i ≡ 1 [ZMOD M i] := by
  classical
  choose k l hl using h
  refine ⟨k, fun i => ?_⟩
  apply Int.modEq_iff_dvd.mpr
  refine ⟨l i, ?_⟩
  unfold crtWeight
  linarith [hl i]

theorem crtShared_congr (M k z : Fin 9 → ℤ) (xi : ℤ) (d : ℕ)
    (hd : 0 < d) (i : Fin 9)
    (hk : crtWeight M k i ≡ 1 [ZMOD M i]) :
    crtShared M k z xi d ≡ z i [ZMOD M i] := by
  rw [crtShared_offset M k z xi d hd i]
  have hzero (a : ℤ) : M i * a ≡ 0 [ZMOD M i] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-a, by ring⟩
  simpa using (((hk.pow d).mul (Int.ModEq.refl (z i))).add (hzero (xi * (∏ s ∈ univ.erase i, M s) + M i ^ (d-1) * ∑ h ∈ univ.erase i, (k h * ∏ s ∈ (univ.erase h).erase i, M s)^d * z h)))

theorem crtShared_exact_of_offset (M k z : Fin 9 → ℤ) (d : ℕ) (target : ℤ)
    (h : (∏ s, M s) ∣ target - ∑ i, crtWeight M k i ^ d * z i) :
    ∃ xi : ℤ, crtShared M k z xi d = target := by
  obtain ⟨xi,hxi⟩ := h
  refine ⟨xi, ?_⟩
  unfold crtShared
  linarith

theorem crtShared_simultaneous (M : Fin 9 → ℤ) (z : Fin 12 → Fin 9 → ℤ)
    (target : Fin 12 → ℤ)
    (hc : Pairwise (Function.onFun IsCoprime M))
    (ht : ∀ j i, z j i ≡ target j [ZMOD M i]) :
    ∃ (k : Fin 9 → ℤ) (xi : Fin 12 → ℤ),
      ∀ j, crtShared M k (z j) (xi j) (sevenStageDegrees j) = target j := by
  have hprod : ∀ i, IsCoprime (∏ s ∈ univ.erase i, M s) (M i) := by
    intro i
    apply IsCoprime.prod_left
    intro s hs
    exact hc (Finset.ne_of_mem_erase hs)
  obtain ⟨k,hk⟩ := crtWeight_unit_choice M hprod
  have hxi : ∀ j, ∃ t : ℤ,
      crtShared M k (z j) t (sevenStageDegrees j) = target j := by
    intro j
    apply crtShared_exact_of_offset
    apply Fintype.prod_dvd_of_coprime hc
    intro i
    have hh := (crtShared_congr M k (z j) 0 (sevenStageDegrees j)
      (sevenStageDegrees_pos j) i (hk i)).trans (ht j i)
    exact Int.modEq_iff_dvd.mp (by simpa [crtShared] using hh)
  choose xi hxi using hxi
  exact ⟨k,xi,hxi⟩

end Multicubes
