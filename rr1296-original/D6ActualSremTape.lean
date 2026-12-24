import D6ActualExtraSources
set_option linter.all false
namespace D6ActualJbase
variable {S : Type*} [CommRing S]
def sremTape (p e : Nat → S) (i : Nat) : S :=
  p i - ∑ j : Fin i, sremTape p e j.val * e (i-j.val)
termination_by i
theorem sremTape_matches (p e Q : Nat → S) (he : e 0=1) (n : Nat)
    (h : ∀ i<n, p i = ∑ j : Fin (i+1), Q j.val * e (i-j.val)) :
    ∀ i<n, sremTape p e i=Q i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hrec (j : Fin i) : sremTape p e j.val=Q j.val := ih j.val j.isLt (lt_trans j.isLt hi)
    rw [sremTape, h i hi, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.sub_self,he,mul_one]
    simp only [hrec]
    ring
#print axioms sremTape_matches
end D6ActualJbase

