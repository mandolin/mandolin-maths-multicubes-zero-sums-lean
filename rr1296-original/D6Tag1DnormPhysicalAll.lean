import D6Tag1DnormSourceSplit
namespace D6Tag1DnormActual
open scoped BigOperators
variable {S : Type*} [CommRing S]
/-- First and third result from original dnorm. Its middle L is not consumed to form W or Hnext. -/
def actualDnormNO (t δ n : Nat→S) (bar : S) :
    (k : Nat) → (Fin (2^k)→S) → S → S×S
  | 0, V,H => (V ⟨0, Nat.two_pow_pos 0⟩,H)
  | k+1,V,H =>
    actualDnormNO t δ n bar k (normW δ k (lower k V) (upper k V))
      (normNextH t δ n k (lower k V) (upper k V) H bar)
theorem actualDnormNO_invariant (t δ n : Nat→S) (x bar r : S)
    (hδ : ∀ i, δ i=t i^2+r*n i) (hx : x*bar=r) :
    ∀ k (V : Fin (2^k)→S) (H : S), devAt t k V=x*H →
      (actualDnormNO t δ n bar k V H).1=x*(actualDnormNO t δ n bar k V H).2 := by
  intro k
  induction k with
  | zero =>
    intro V H hV
    simpa [actualDnormNO,devAt,maskPrefix,Fin.sum_univ_one] using hV
  | succ k ih =>
    intro V H hV
    rw [dev_split_source] at hV
    simp only [actualDnormNO]
    apply ih
    exact norm_stage_actual t δ n x bar r H k (lower k V) (upper k V) hδ hx hV
#print axioms actualDnormNO_invariant
end D6Tag1DnormActual
