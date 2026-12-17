import Multicubes.LocalTwoCertificate0
import Multicubes.LocalTwoCertificate1
import Multicubes.LocalTwoCertificate2
import Multicubes.LocalTwoCertificate3
import Multicubes.LocalTwoCertificate4
import Multicubes.LocalTwoCertificate5
import Multicubes.LocalTwoCertificate6
import Multicubes.LocalTwoCertificate7
namespace Multicubes

def twoWitnessRows : List (List ℤ) :=
  twoWitnessBlock0 ++ twoWitnessBlock1 ++ twoWitnessBlock2 ++ twoWitnessBlock3 ++ twoWitnessBlock4 ++ twoWitnessBlock5 ++ twoWitnessBlock6 ++ twoWitnessBlock7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem twoWitnessRows_length : twoWitnessRows.length = twoTargets.length := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem twoWitnessRows_valid :
    (twoTargets.zipWith (checkWitnessRow 2) twoWitnessRows).all id = true := by decide

theorem witness_of_zip {A B : Type} (xs : List A) (ys : List B)
    (f : A → B → Bool) (hl : xs.length = ys.length)
    (hv : (xs.zipWith f ys).all id = true) :
    ∀ x ∈ xs, ∃ y ∈ ys, f x y = true := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    cases ys with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true] at hv
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, by simp, hv.1⟩
      · obtain ⟨y, hy, hf⟩ := ih bs hl hv.2 x hx
        exact ⟨y, by simp [hy], hf⟩

theorem two_target_witness (x : List ℕ) (hx : x ∈ twoTargets) :
    ∃ w ∈ twoWitnessRows, checkWitnessRow 2 x w = true :=
  witness_of_zip twoTargets twoWitnessRows (checkWitnessRow 2)
    twoWitnessRows_length.symm twoWitnessRows_valid x hx

theorem three_target_witness (x : List ℕ) (hx : x ∈ threeTargets) :
    ∃ w ∈ threeWitnessRows, checkWitnessRow 3 x w = true :=
  witness_of_zip threeTargets threeWitnessRows (checkWitnessRow 3)
    threeWitnessRows_length.symm threeWitnessRows_valid x hx

end Multicubes
