import D6Tag1LiteralMM
import D6Tag1DirectReadTapes
import D6Tag1ActualMatrixBanks
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def literalXPow (d : Fin 364→A) (f : Fin 34→PT) {w : Nat} (a : Fin (w+1)→PT) : Nat→Fin 33→PT
  | 0 => shortReadTape a 33
  | n+1 => literalMM d f (literalXPow d f a n) a
theorem literalXPow_read (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (f : Fin 34→PT) (hf : (bankPoly φ d f).Monic) (hn : (bankPoly φ d f).natDegree=33)
    {w : Nat} (a : Fin (w+1)→PT) (hw : w<33) (n : Nat) :
    let F := bankPoly φ d f
    let aK := mk F (bankPoly φ d a)
    mk F (bankPoly φ d (literalXPow d f a n))=aK^(n+1) := by
  let F := bankPoly φ d f
  let aK := mk F (bankPoly φ d a)
  have hD : F.natDegree ≠ 0 := by change (bankPoly φ d f).natDegree≠0; omega
  change mk F (bankPoly φ d (literalXPow d f a n))=aK^(n+1)
  induction n with
  | zero =>
    have hh : bankPoly φ d (literalXPow d f a 0)=bankPoly φ d a := by
      apply bankPoly_eq_of_coeffs φ d
      · exact (bank_poly_deg φ d a).trans_lt hw
      · intro k
        exact bankTape_coeff φ d a k.val
    rw [hh]
    exact (pow_one aK).symm
  | succ n ih =>
    let u := bankPoly φ d (literalXPow d f a n)*bankPoly φ d a
    have hh : bankPoly φ d (literalXPow d f a (n+1))=u%ₘ F := by
      apply bankPoly_eq_of_coeffs φ d
      · rw [←hn]
        exact natDegree_modByMonic_lt u hf (by intro h; rw [h,natDegree_one] at hD; exact hD rfl)
      · intro k
        exact literalMM_coeff φ d hd f hf hn (literalXPow d f a n) a k
    have hk : mk F (u%ₘ F)=mk F u := by
      have ht := modByMonic_add_div u F
      have he := congrArg (mk F) ht
      simpa [map_add,map_mul,mk_self] using he
    rw [hh,hk]
    change mk F (bankPoly φ d (literalXPow d f a n)*bankPoly φ d a)=_
    rw [map_mul,ih,pow_succ]
    rfl
#print axioms literalXPow_read
end D6Tag1ActualUpperPorts


