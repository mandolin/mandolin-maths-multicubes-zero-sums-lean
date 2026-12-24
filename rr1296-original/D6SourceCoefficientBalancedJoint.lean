import D6SourceCoefficientJointAssoc
namespace D6ActualAtlasJoin
variable {R : Type} [CommRing R]
def pairRound : List (Quad R) → List (Quad R)
 | x::y::xs => joint x y :: pairRound xs
 | xs => xs
theorem pairRound_fold (xs : List (Quad R)) (a : Quad R) :
  (pairRound xs).foldl joint a = xs.foldl joint a := by
  induction xs using pairRound.induct generalizing a with
  | case1 x y xs ih =>
    simp only [pairRound,List.foldl_cons]
    rw [ih,joint_assoc_all]
  | case2 xs h => 
    cases xs with
    | nil => simp [pairRound]
    | cons x xs => cases xs with
      | nil => simp [pairRound]
      | cons y ys => exact False.elim (h x y ys rfl)
def pairRounds : Nat → List (Quad R) → List (Quad R)
 | 0, xs => xs
 | k+1, xs => pairRounds k (pairRound xs)
theorem pairRounds_fold (k:Nat) (xs : List (Quad R)) (a:Quad R):
 (pairRounds k xs).foldl joint a = xs.foldl joint a := by
 induction k generalizing xs with
 | zero => rfl
 | succ k ih => rw [pairRounds,ih,pairRound_fold]
theorem pairRound_length (xs : List (Quad R)) :
 (pairRound xs).length=(xs.length+1)/2 := by
 induction xs using pairRound.induct with
 | case1 x y xs ih => simp only [pairRound,List.length_cons,ih]; omega
 | case2 xs h =>
   cases xs with
   | nil => simp [pairRound]
   | cons x xs => cases xs with
     | nil => simp [pairRound]
     | cons y ys => exact False.elim (h x y ys rfl)
def balanced (xs:List (Quad R)):Quad R :=
 (pairRounds 11 xs).foldl joint neutral
theorem balanced_eq (xs:List (Quad R)):balanced xs=xs.foldl joint neutral:=pairRounds_fold 11 xs neutral
theorem balanced_length1296 (xs:List (Quad R))(h:xs.length=1296):
 (pairRounds 11 xs).length=1:=by
 norm_num [pairRounds,pairRound_length,h]
#print axioms pairRound_fold
#print axioms pairRounds_fold
#print axioms pairRound_length
#print axioms balanced_eq
#print axioms balanced_length1296
end D6ActualAtlasJoin


