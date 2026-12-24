import D6SourceMultiRow
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open D6Tag1ActualUpperPorts D6LiteralTapes Polynomial D6FormalActualPorts D6Tag1ActualCRT D6LiteralTapes
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (I) A
def genericMM (d : I→A) (f : Fin 34→PT) {w : Nat}
    (x : Fin 33→PT) (a : Fin (w+1)→PT) (k : Fin 33) : PT :=
  pMonicRem d (generalBankTape f) 33 (mulTape d x a) w k.val
theorem genericMM_coeff (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (f : Fin 34→PT) (hf : (crtTapePoly φ d f).Monic) (hn : (crtTapePoly φ d f).natDegree=33)
    {w : Nat} (x : Fin 33→PT) (a : Fin (w+1)→PT) (k : Fin 33) :
    value φ d (genericMM d f x a k)=((crtTapePoly φ d x * crtTapePoly φ d a)%ₘ crtTapePoly φ d f).coeff k.val := by
  let u := crtTapePoly φ d x * crtTapePoly φ d a
  have hu : u.degree<((33+w:Nat):WithBot Nat) := by
    have hz : u.natDegree ≤ 32+w := natDegree_mul_le.trans (Nat.add_le_add (general_bank_poly_deg φ d x) (general_bank_poly_deg φ d a))
    exact u.degree_le_natDegree.trans_lt (by exact_mod_cast (show u.natDegree < 33+w by omega))
  exact physical_rem_value φ d hd (generalBankTape f) (mulTape d x a) (crtTapePoly φ d f) u 33 w
    (generalBankTape_coeff φ d f) (mulTape_coeff φ d hd x a) hf hn hu k.val
#print axioms genericMM_coeff
end AtlasD6SourceMultiCRT


