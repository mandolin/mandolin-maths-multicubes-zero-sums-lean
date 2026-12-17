import Multicubes.Permutation

namespace Multicubes

theorem exactCover_of_finite_index {n : ℕ} (I : Type) [Fintype I]
    (r : I → ℕ) (F : (j : I) → PolyMap (r j) n)
    (hs : ∀ j, IsZeroMap (F j))
    (hr : ∀ x : Fin n → ℤ, cubeSum x = 0 →
      ∃ j : I, ∃ t : Fin (r j) → ℤ, evaluate (F j) t = x) :
    HasExactCover n := by
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, fun j => r (e.symm j),
    fun j => F (e.symm j), ?_, ?_⟩
  · intro j
    exact hs (e.symm j)
  · intro x hx
    obtain ⟨j, t, ht⟩ := hr x hx
    refine ⟨e j, ?_⟩
    change ∃ t : Fin (r (e.symm (e j))) → ℤ,
      evaluate (F (e.symm (e j))) t = x
    rw [e.symm_apply_apply j]
    exact ⟨t, ht⟩

theorem five_cover_from_general {k : ℕ}
    (r : Fin k → ℕ) (F : (j : Fin k) → PolyMap (r j) 5)
    (hs : ∀ j, IsZeroMap (F j))
    (hr : ∀ x : Fin 5 → ℤ, cubeSum x = 0 → ¬ IsPairedFive x →
      ∃ j : Fin k, ∃ t : Fin (r j) → ℤ, evaluate (F j) t = x) :
    HasExactCover 5 := by
  classical
  let R : Equiv.Perm (Fin 5) ⊕ Fin k → ℕ := Sum.elim (fun _ => 2) r
  let G : (j : Equiv.Perm (Fin 5) ⊕ Fin k) → PolyMap (R j) 5 :=
    fun j => match j with
      | .inl e => permute e pairedFive
      | .inr i => F i
  apply exactCover_of_finite_index _ R G
  · intro j
    cases j with
    | inl e => exact pairedFive_all_sound e
    | inr i => exact hs i
  · intro x hx
    by_cases hp : IsPairedFive x
    · obtain ⟨e, t, ht⟩ := pairedFive_all_recover x hp
      exact ⟨Sum.inl e, t, ht⟩
    · obtain ⟨i, t, ht⟩ := hr x hx hp
      exact ⟨Sum.inr i, t, ht⟩

end Multicubes
