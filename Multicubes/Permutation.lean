import Multicubes.PairedFive

namespace Multicubes

def permute {n : ℕ} {R : Type*} (e : Equiv.Perm (Fin n))
    (x : Fin n → R) : Fin n → R := fun i => x (e i)

theorem cubeSum_permute {n : ℕ} (e : Equiv.Perm (Fin n))
    (x : Fin n → ℤ) : cubeSum (permute e x) = cubeSum x := by
  exact Equiv.sum_comp e (fun i => x i ^ 3)

theorem zeroMap_permute {r n : ℕ} (e : Equiv.Perm (Fin n))
    (F : PolyMap r n) (h : IsZeroMap F) :
    IsZeroMap (permute e F) := by
  unfold IsZeroMap at *
  exact (Equiv.sum_comp e (fun i => F i ^ 3)).trans h

theorem evaluate_permute {r n : ℕ} (e : Equiv.Perm (Fin n))
    (F : PolyMap r n) (t : Fin r → ℤ) :
    evaluate (permute e F) t = permute e (evaluate F t) := rfl

def IsPairedFive (x : Fin 5 → ℤ) : Prop :=
  ∃ e : Equiv.Perm (Fin 5),
    x (e 1) = -x (e 0) ∧ x (e 3) = -x (e 2) ∧ x (e 4) = 0

theorem pairedFive_all_recover (x : Fin 5 → ℤ) (h : IsPairedFive x) :
    ∃ e : Equiv.Perm (Fin 5), ∃ t : Fin 2 → ℤ,
      evaluate (permute e pairedFive) t = x := by
  obtain ⟨e, h1, h3, h4⟩ := h
  obtain ⟨t, ht⟩ := pairedFive_recover (permute e x) h1 h3 h4
  refine ⟨e.symm, t, ?_⟩
  rw [evaluate_permute, ht]
  funext i
  simp [permute]

theorem pairedFive_all_sound (e : Equiv.Perm (Fin 5)) :
    IsZeroMap (permute e pairedFive) :=
  zeroMap_permute e pairedFive pairedFive_zero

end Multicubes
