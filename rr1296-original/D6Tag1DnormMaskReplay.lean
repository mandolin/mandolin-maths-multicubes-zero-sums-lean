import D6Tag1DnormMask4
namespace D6Tag1DnormActual
variable {S : Type*} [CommRing S]
def maskPrefix (t : Nat→S) (k m : Nat) : S :=
  (List.range k).foldl (fun z j => if m.testBit j then z*t j else z) 1
theorem prefix_next (a : Nat→S) (k m : Nat) :
    maskPrefix a (k+1) m = if m.testBit k then maskPrefix a k m*a k else maskPrefix a k m := by
  simp [maskPrefix,List.range_succ,List.foldl_append]
theorem maskErr_replay (t δ n : Nat→S) (r : S)
    (hδ : ∀ k, δ k=t k^2+r*n k) (k m : Nat) :
    maskPrefix δ k m=(maskPrefix t k m)^2+r*maskErr t δ n k m := by
  induction k with
  | zero => simp [maskPrefix,maskErr]
  | succ k ih =>
    rw [prefix_next,prefix_next]
    by_cases h : m.testBit k = true
    · simp only [h,if_true,maskErr]
      exact extendErr_exact r _ _ _ (maskPrefix t k m) (t k) _ ih (hδ k)
    · simp only [h,if_false,maskErr]
      exact ih
#print axioms maskErr_replay
end D6Tag1DnormActual

