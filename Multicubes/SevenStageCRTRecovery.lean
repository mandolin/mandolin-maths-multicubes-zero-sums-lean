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
  have hh := ((hk.pow d).mul (Int.ModEq.refl (z i))).add (hzero _)
  simpa using hh

theorem crtShared_exact_of_offset (M k z : Fin 9 → ℤ) (d : ℕ) (target : ℤ)
    (h : (∏ s, M s) ∣ target - ∑ i, crtWeight M k i ^ d * z i) :
    ∃ xi : ℤ, crtShared M k z xi d = target := by
  obtain ⟨xi,hxi⟩ := h
  refine ⟨xi, ?_⟩
  unfold crtShared
  linarith

end Multicubes
