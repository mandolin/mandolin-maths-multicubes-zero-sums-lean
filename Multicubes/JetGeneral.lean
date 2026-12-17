import Multicubes.JetQuotient
namespace Multicubes
variable {R : Type*} [CommRing R]

def jetEval (t : R) : List R → R → R
  | [], q => q
  | c :: cs, q => c + t * jetEval t cs q

theorem jetEval_zero_prefix (t q : R) (cs : List R)
    (h : ∀ c ∈ cs, c = 0) :
    jetEval t cs q = t^cs.length*q := by
  induction cs with
  | nil => simp [jetEval]
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht : ∀ a ∈ cs, a = 0 := by
      intro a ha
      exact h a (by simp [ha])
    simp only [jetEval, hc, zero_add, List.length_cons, pow_succ]
    rw [ih ht]
    ring

def jetShift (t : R) (cs : List R) (q a : R) : List R × R :=
  match cs with
  | [] => ([], a + t*q)
  | c :: rest => (a :: rest.map (fun _ => 0), jetEval t cs q)

theorem jetEval_append (t : R) (cs ds : List R) (q : R) :
    jetEval t (cs ++ ds) q = jetEval t cs (jetEval t ds q) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [jetEval, ih]

theorem jetEval_replicate_zero (t q : R) (n : ℕ) :
    jetEval t (List.replicate n 0) q = t^n*q := by
  simpa using jetEval_zero_prefix t q (List.replicate n 0) (by simp)

end Multicubes
