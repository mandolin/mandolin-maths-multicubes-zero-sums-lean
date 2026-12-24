import D6Tag1ActualUpperRow
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts D6Tag1ActualCRT D6LiteralTapes
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def literalMM (d : Fin 364→A) (f : Fin 34→PT) {w : Nat}
    (x : Fin 33→PT) (a : Fin (w+1)→PT) (k : Fin 33) : PT :=
  pMonicRem d (bankTape f) 33 (mulTape d x a) w k.val
theorem literalMM_coeff (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (f : Fin 34→PT) (hf : (bankPoly φ d f).Monic) (hn : (bankPoly φ d f).natDegree=33)
    {w : Nat} (x : Fin 33→PT) (a : Fin (w+1)→PT) (k : Fin 33) :
    value φ d (literalMM d f x a k)=((bankPoly φ d x * bankPoly φ d a)%ₘ bankPoly φ d f).coeff k.val := by
  let u := bankPoly φ d x * bankPoly φ d a
  have hu : u.degree<((33+w:Nat):WithBot Nat) := by
    have hz : u.natDegree ≤ 32+w := natDegree_mul_le.trans (Nat.add_le_add (bank_poly_deg φ d x) (bank_poly_deg φ d a))
    exact u.degree_le_natDegree.trans_lt (by exact_mod_cast (show u.natDegree < 33+w by omega))
  exact physical_rem_value φ d hd (bankTape f) (mulTape d x a) (bankPoly φ d f) u 33 w
    (bankTape_coeff φ d f) (mulTape_coeff φ d hd x a) hf hn hu k.val
#print axioms literalMM_coeff
end D6Tag1ActualUpperPorts

