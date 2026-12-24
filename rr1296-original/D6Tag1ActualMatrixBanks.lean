import D6Tag1ActualUpperRow
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts D6LiteralTapes D6Tag1ActualCRT GammaActualUpperRemainders
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def tag1Rows (d : Fin 364→A) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (v : Fin 33→PT) (e : Fin 9→PT) : Nat→(Fin 33→PT)×(Fin 9→PT)
  | 0 => (v,e)
  | n+1 =>
    let s := tag1Rows d D f Ef v e n
    (vStepTag1 d f s.1,eStepTag1 d D Ef s.1 s.2)
def tag1M (d : Fin 364→A) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (v : Fin 33→PT) (e : Fin 9→PT) : Matrix (Fin 33) (Fin 33) PT :=
  fun i j => (tag1Rows d D f Ef v e j.val).1 i
def tag1N (d : Fin 364→A) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (v : Fin 33→PT) (e : Fin 9→PT) : Matrix (Fin 33) (Fin 33) PT :=
  fun i j => let s := tag1Rows d D f Ef v e j.val
             if h : i.val<9 then s.2 ⟨i.val,h⟩ else s.1 i
theorem bankPoly_eq_of_coeffs (φ : A→+*K) (d : Fin 364→A) {n : Nat} (a : Fin n→PT) (p : K[X])
    (hb : p.natDegree<n) (h : ∀ k,value φ d (a k)=p.coeff k.val) :
    bankPoly φ d a=p := by
  apply Polynomial.ext
  intro k
  unfold bankPoly
  rw [polyOf_coeff]
  by_cases hk : k<n
  · rw [dif_pos hk]
    exact h ⟨k,hk⟩
  · rw [dif_neg hk,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<k)]
theorem tag1Rows_values (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (hf : (bankPoly φ d f).Monic) (hf33 : (bankPoly φ d f).natDegree=33) (n : Nat) :
    let ps := tag1Rows d D f Ef v e n
    let I := iterateRows (bankPoly φ d D) (bankPoly φ d f) (bankPoly φ d Ef)
      (bankPoly φ d v) (bankPoly φ d e) n
    bankPoly φ d ps.1=I.1 ∧ bankPoly φ d ps.2=I.2 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    dsimp only at ih
    rcases ih with ⟨hv,he⟩
    let s := tag1Rows d D f Ef v e n
    let p := (iterateRows (bankPoly φ d D) (bankPoly φ d f) (bankPoly φ d Ef) (bankPoly φ d v) (bankPoly φ d e) n)
    have hp : p.1.natDegree<33 := actual_rows_bounded _ _ _ _ _ hf hf33
      ((bank_poly_deg φ d v).trans_lt (by decide : 32<33)) n
    change bankPoly φ d (vStepTag1 d f s.1)=row (bankPoly φ d f) p.1 ∧
      bankPoly φ d (eStepTag1 d D Ef s.1 s.2)=error (bankPoly φ d D) (bankPoly φ d Ef) p.1 p.2
    have hv' : bankPoly φ d s.1=p.1 := hv
    have he' : bankPoly φ d s.2=p.2 := he
    constructor
    · apply bankPoly_eq_of_coeffs _ _ _ _ (actual_upper_row_bound _ _ hf hf33 hp)
      intro i
      rw [vStepTag1_value φ d hd,hv']
    · have hE : (error (bankPoly φ d D) (bankPoly φ d Ef) p.1 p.2).natDegree < 9 := by
        unfold error
        have deg := degree_modByMonic_lt (X*p.2-C (p.1.coeff 32)*bankPoly φ d Ef) hD
        rw [degree_eq_natDegree hD.ne_zero,hD9] at deg
        apply Nat.lt_succ_of_le
        apply natDegree_le_iff_coeff_eq_zero.2
        intro k hk
        exact coeff_eq_zero_of_degree_lt (deg.trans_le (by exact_mod_cast (show 9≤k by omega)))
      apply bankPoly_eq_of_coeffs _ _ _ _ hE
      intro i
      rw [eStepTag1_value φ d hd _ _ _ _ _ hD hD9,hv',he']
#print axioms tag1Rows_values
end D6Tag1ActualUpperPorts

