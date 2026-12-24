import D6Tag1LiteralCols
import D6Tag1LiteralXPow
import D6Tag1LiteralJacBorder
import D6Tag1LiteralPD
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT GammaUpperProductionCore GammaActualQuotientMul
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
noncomputable def literalJAt (d : Fin 364→A) (f : Fin 34→PT) {n : Nat} (hn : n=33)
    (M : Matrix (Fin n) (Fin n) PT) (p : Fin n→PT)
    {w : Nat} (a : Fin (w+1)→PT) (j : Nat) : PT :=
  literalJacPort d M
    (fun i=>literalXPow d f a j (Fin.cast hn i))
    (fun i=> if i.val=0 then pConst 1 else pConst 0)
    p (actualPhiY d p (actualCols d f (shortReadTape a 33) hn))
theorem literalJAt_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (Ef : Fin 9→PT) (e : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (f : Fin 34→PT) (hf : (bankPoly φ d f).Monic) (hn : (bankPoly φ d f).natDegree=33)
    (α : AdjoinRoot (bankPoly φ d f)) (M : Matrix (Fin (bankPoly φ d f).natDegree) (Fin (bankPoly φ d f).natDegree) PT)
    (p : Fin (bankPoly φ d f).natDegree→PT) (hM : M.map (value φ d)=alphaMatrix (bankPoly φ d f) hf α)
    {w : Nat} (a : Fin (w+1)→PT) (hw : w<33) (j : Nat) :
    value φ d (literalJAt d f hn M p a j)=
      jacActual (bankPoly φ d f) hf α (value φ d ∘ p) (mk (bankPoly φ d f) (bankPoly φ d a))
      ((mk (bankPoly φ d f) (bankPoly φ d a))^(j+1)) := by
  let F := bankPoly φ d f
  let aK := mk F (bankPoly φ d a)
  have ha : bankPoly φ d (shortReadTape a 33)=bankPoly φ d a := by
    apply bankPoly_eq_of_coeffs φ d
    · exact (bank_poly_deg φ d a).trans_lt hw
    · intro i
      exact bankTape_coeff φ d a i.val
  have hy := actualCols_read φ d hd D f Ef (shortReadTape a 33) e hD hD9 hf hn
  rw [ha] at hy
  have hx : value φ d ∘ (fun i : Fin F.natDegree=>literalXPow d f a j (Fin.cast hn i)) =
      (powerBasisAux' hf).repr (aK^(j+1)) := by
    funext i
    rw [←literalXPow_read φ d hd f hf hn a hw j]
    have hh : (bankPoly φ d (literalXPow d f a j)).degree<F.degree := by
      rw [degree_eq_natDegree hf.ne_zero,hn]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast (bank_poly_deg φ d (literalXPow d f a j)).trans_lt (by decide : 32<33))
    have hr := shortReadTape_repr φ d F hf (literalXPow d f a j) hh i
    unfold shortReadTape bankTape at hr
    rw [dif_pos (show i.val<33 from (Fin.cast hn i).isLt)] at hr
    exact hr
  have h1 : value φ d ∘ (fun i : Fin F.natDegree=>if i.val=0 then pConst 1 else pConst 0) =
      (powerBasisAux' hf).repr (1:AdjoinRoot F) := by
    funext i
    rw [true_repr_one F hf hn i]
    change value φ d (if i.val=0 then pConst 1 else pConst 0)=_
    by_cases hi : i.val=0 <;> simp [hi,Fin.ext_iff,value_const]
  rw [literalJAt,literalJac_value φ d hd,hM,hx,h1,actualPhiY_read φ d hd,hy]
  rfl
#print axioms literalJAt_value
end D6Tag1ActualUpperPorts


