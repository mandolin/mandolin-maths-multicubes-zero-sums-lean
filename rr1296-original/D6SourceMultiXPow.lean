import D6SourceMultiMM
import D6SourceMultiDirectRead
import D6SourceMultiMatrixBanks
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open D6Tag1ActualUpperPorts D6LiteralTapes Polynomial AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (I) A
def genericXPow (d : I→A) (f : Fin 34→PT) {w : Nat} (a : Fin (w+1)→PT) : Nat→Fin 33→PT
  | 0 => genericShortReadTape a 33
  | n+1 => genericMM d f (genericXPow d f a n) a
theorem genericXPow_read (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (f : Fin 34→PT) (hf : (crtTapePoly φ d f).Monic) (hn : (crtTapePoly φ d f).natDegree=33)
    {w : Nat} (a : Fin (w+1)→PT) (hw : w<33) (n : Nat) :
    let F := crtTapePoly φ d f
    let aK := mk F (crtTapePoly φ d a)
    mk F (crtTapePoly φ d (genericXPow d f a n))=aK^(n+1) := by
  let F := crtTapePoly φ d f
  let aK := mk F (crtTapePoly φ d a)
  have hD : F.natDegree ≠ 0 := by change (crtTapePoly φ d f).natDegree≠0; omega
  change mk F (crtTapePoly φ d (genericXPow d f a n))=aK^(n+1)
  induction n with
  | zero =>
    have hh : crtTapePoly φ d (genericXPow d f a 0)=crtTapePoly φ d a := by
      apply crtTapePoly_eq_of_coeffs φ d
      · exact (general_bank_poly_deg φ d a).trans_lt hw
      · intro k
        exact generalBankTape_coeff φ d a k.val
    rw [hh]
    exact (pow_one aK).symm
  | succ n ih =>
    let u := crtTapePoly φ d (genericXPow d f a n)*crtTapePoly φ d a
    have hh : crtTapePoly φ d (genericXPow d f a (n+1))=u%ₘ F := by
      apply crtTapePoly_eq_of_coeffs φ d
      · rw [←hn]
        exact natDegree_modByMonic_lt u hf (by intro h; rw [h,natDegree_one] at hD; exact hD rfl)
      · intro k
        exact genericMM_coeff φ d hd f hf hn (genericXPow d f a n) a k
    have hk : mk F (u%ₘ F)=mk F u := by
      have ht := modByMonic_add_div u F
      have he := congrArg (mk F) ht
      simpa [map_add,map_mul,mk_self] using he
    rw [hh,hk]
    change mk F (crtTapePoly φ d (genericXPow d f a n)*crtTapePoly φ d a)=_
    rw [map_mul,ih,pow_succ]
    rfl
#print axioms genericXPow_read
end AtlasD6SourceMultiCRT



