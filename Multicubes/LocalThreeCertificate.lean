import Multicubes.LocalWitness
namespace Multicubes

-- Witnesses in lexicographic target order from anc/five/local-75.json.
def threeWitnessRows : List (List ℤ) :=
  [[2,1,1,1,1,2],
   [2,1,0,1,0,1],
   [0,1,1,0,1,1],
   [3,1,1,1,1,1],
   [0,1,1,0,1,1],
   [0,1,1,1,0,1],
   [2,1,1,0,1,0],
   [3,1,1,0,1,1],
   [2,1,1,2,1,1],
   [3,1,1,0,0,1],
   [0,1,1,1,0,1],
   [0,1,1,2,0,1],
   [1,1,1,1,0,1],
   [0,1,1,0,1,0],
   [1,1,1,2,0,1],
   [1,1,0,1,1,2],
   [2,1,1,0,1,1],
   [0,1,0,1,0,1],
   [1,1,1,0,1,1],
   [0,1,1,0,1,2],
   [0,1,1,2,0,1],
   [2,1,1,2,0,1],
   [0,1,1,2,1,1],
   [1,1,1,0,1,1],
   [0,1,1,1,1,1]]

def checkWitnessRow (p : ℕ) (x : List ℕ) (w : List ℤ) : Bool :=
  match w with
  | [j,e,a,b,c,d] => localWitness p (x.map Int.ofNat) j.toNat e a b c d
  | _ => false

theorem threeWitnessRows_length : threeWitnessRows.length = threeTargets.length := by decide

theorem threeWitnessRows_valid :
    (threeTargets.zipWith (checkWitnessRow 3) threeWitnessRows).all id = true := by decide

end Multicubes
