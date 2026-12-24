import D6SourceMultiRow
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial D6FormalActualPorts D6LiteralTapes GammaActualUpperRemainders
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (I) A
def genericRows (d : I→A) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (v : Fin 33→PT) (e : Fin 9→PT) : Nat→(Fin 33→PT)×(Fin 9→PT)
  | 0 => (v,e)
  | n+1 =>
    let s := genericRows d D f Ef v e n
    (generalVStep d f s.1,generalEStep d D Ef s.1 s.2)
def genericM (d : I→A) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (v : Fin 33→PT) (e : Fin 9→PT) : Matrix (Fin 33) (Fin 33) PT :=
  fun i j => (genericRows d D f Ef v e j.val).1 i
def genericN (d : I→A) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (v : Fin 33→PT) (e : Fin 9→PT) : Matrix (Fin 33) (Fin 33) PT :=
  fun i j => let s := genericRows d D f Ef v e j.val
             if h : i.val<9 then s.2 ⟨i.val,h⟩ else s.1 i
theorem crtTapePoly_eq_of_coeffs (φ : A→+*K) (d : I→A) {n : Nat} (a : Fin n→PT) (p : K[X])
    (hb : p.natDegree<n) (h : ∀ k,value φ d (a k)=p.coeff k.val) :
    crtTapePoly φ d a=p := by
  apply Polynomial.ext
  intro k
  unfold crtTapePoly
  rw [polyOf_coeff]
  by_cases hk : k<n
  · rw [dif_pos hk]
    exact h ⟨k,hk⟩
  · rw [dif_neg hk,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<k)]
theorem genericRows_values (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT)
    (hD : (crtTapePoly φ d D).Monic) (hD9 : (crtTapePoly φ d D).natDegree=9)
    (hf : (crtTapePoly φ d f).Monic) (hf33 : (crtTapePoly φ d f).natDegree=33) (n : Nat) :
    let ps := genericRows d D f Ef v e n
    let I := iterateRows (crtTapePoly φ d D) (crtTapePoly φ d f) (crtTapePoly φ d Ef)
      (crtTapePoly φ d v) (crtTapePoly φ d e) n
    crtTapePoly φ d ps.1=I.1 ∧ crtTapePoly φ d ps.2=I.2 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    dsimp only at ih
    rcases ih with ⟨hv,he⟩
    let s := genericRows d D f Ef v e n
    let p := (iterateRows (crtTapePoly φ d D) (crtTapePoly φ d f) (crtTapePoly φ d Ef) (crtTapePoly φ d v) (crtTapePoly φ d e) n)
    have hp : p.1.natDegree<33 := actual_rows_bounded _ _ _ _ _ hf hf33
      ((general_bank_poly_deg φ d v).trans_lt (by decide : 32<33)) n
    change crtTapePoly φ d (generalVStep d f s.1)=row (crtTapePoly φ d f) p.1 ∧
      crtTapePoly φ d (generalEStep d D Ef s.1 s.2)=error (crtTapePoly φ d D) (crtTapePoly φ d Ef) p.1 p.2
    have hv' : crtTapePoly φ d s.1=p.1 := hv
    have he' : crtTapePoly φ d s.2=p.2 := he
    constructor
    · apply crtTapePoly_eq_of_coeffs _ _ _ _ (actual_upper_row_bound _ _ hf hf33 hp)
      intro i
      rw [generalVStep_value φ d hd,hv']
    · have hE : (error (crtTapePoly φ d D) (crtTapePoly φ d Ef) p.1 p.2).natDegree < 9 := by
        unfold error
        have deg := degree_modByMonic_lt (X*p.2-C (p.1.coeff 32)*crtTapePoly φ d Ef) hD
        rw [degree_eq_natDegree hD.ne_zero,hD9] at deg
        apply Nat.lt_succ_of_le
        apply natDegree_le_iff_coeff_eq_zero.2
        intro k hk
        exact coeff_eq_zero_of_degree_lt (deg.trans_le (by exact_mod_cast (show 9≤k by omega)))
      apply crtTapePoly_eq_of_coeffs _ _ _ _ hE
      intro i
      rw [generalEStep_value φ d hd _ _ _ _ _ hD hD9,hv',he']
#print axioms genericRows_values
end AtlasD6SourceMultiCRT


