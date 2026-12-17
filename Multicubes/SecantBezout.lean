import Multicubes.SecantFactorControl
import Mathlib.Data.Int.GCD
namespace Multicubes

def recoveryGCD (ds : List ℤ) : ℤ :=
  match ds with
  | [] => 0
  | d :: ts => (d.gcd (recoveryGCD ts) : ℤ)

def recoverChainCombination {n : ℕ} (ys : List (List (Fin n → ℤ))) (x : Fin n → ℤ) : Fin n → ℤ :=
  match ys with
  | [] => fun _ => 0
  | z :: zs =>
    let d := reverseFactor z x
    let g := recoveryGCD (zs.map (fun t => reverseFactor t x))
    fun i => d.gcdA g * secantChain z.reverse (secantChain z x) i +
      d.gcdB g * recoverChainCombination zs x i

theorem recoverChainCombination_gcd {n : ℕ} (ys : List (List (Fin n → ℤ)))
    (x : Fin n → ℤ) (hy : ∀ z ∈ ys, ∀ y ∈ z, cubeSum y = 0) :
    recoverChainCombination ys x =
      scaledPoint (recoveryGCD (ys.map (fun z => reverseFactor z x))) x := by
  induction ys with
  | nil =>
    funext i
    simp [recoverChainCombination, recoveryGCD, scaledPoint]
  | cons z zs ih =>
    have hz : ∀ y ∈ z, cubeSum y = 0 := hy z (by simp)
    have ht : ∀ t ∈ zs, ∀ y ∈ t, cubeSum y = 0 := by
      intro t ht
      exact hy t (by simp [ht])
    simp only [recoverChainCombination, List.map_cons, recoveryGCD]
    rw [secantChain_reverse z x hz, ih ht]
    funext i
    simp only [scaledPoint]
    rw [Int.gcd_eq_gcd_ab]
    ring

theorem recoverChainCombination_exact {n : ℕ} (ys : List (List (Fin n → ℤ)))
    (x : Fin n → ℤ) (hy : ∀ z ∈ ys, ∀ y ∈ z, cubeSum y = 0)
    (hg : recoveryGCD (ys.map (fun z => reverseFactor z x)) = 1) :
    recoverChainCombination ys x = x := by
  rw [recoverChainCombination_gcd ys x hy, hg]
  funext i
  simp [scaledPoint]

end Multicubes
