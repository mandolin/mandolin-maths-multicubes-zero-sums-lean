import Multicubes.ExactScale

namespace Multicubes

noncomputable def pairedFive : PolyMap 2 5 :=
  ![MvPolynomial.X 0, -MvPolynomial.X 0,
    MvPolynomial.X 1, -MvPolynomial.X 1, 0]

theorem pairedFive_zero : IsZeroMap pairedFive := by
  unfold IsZeroMap pairedFive
  simp [Fin.sum_univ_succ]
  ring

theorem pairedFive_eval (a b : ℤ) :
    evaluate pairedFive ![a,b] = ![a,-a,b,-b,0] := by
  funext i
  fin_cases i <;> simp [evaluate, pairedFive]

theorem pairedFive_recover (x : Fin 5 → ℤ)
    (h1 : x 1 = -x 0) (h3 : x 3 = -x 2) (h4 : x 4 = 0) :
    ∃ t : Fin 2 → ℤ, evaluate pairedFive t = x := by
  refine ⟨![x 0,x 2], ?_⟩
  rw [pairedFive_eval]
  funext i
  fin_cases i <;> simp [h1, h3, h4]

end Multicubes
