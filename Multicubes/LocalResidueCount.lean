import Multicubes.LocalThree
namespace Multicubes

def normalized (p : ℕ) (xs : List ℕ) : Bool :=
  (xs.find? (fun x => x % p != 0)) == some 1

def residueTuples (m : ℕ) : List (List ℕ) :=
  (List.range m).flatMap fun a =>
  (List.range m).flatMap fun b =>
  (List.range m).flatMap fun c =>
  (List.range m).flatMap fun d =>
  (List.range m).map fun e => [a,b,c,d,e]

def twoTargets : List (List ℕ) :=
  (residueTuples 8).filter fun xs =>
    normalized 2 xs && ((xs.map (fun x => x^3)).sum % 8 == 0)

def threeTargets : List (List ℕ) :=
  (residueTuples 3).filter fun xs =>
    normalized 3 xs && (xs.count 1 == xs.count 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem twoTargets_count : twoTargets.length = 960 := by decide

theorem threeTargets_count : threeTargets.length = 25 := by decide

end Multicubes
