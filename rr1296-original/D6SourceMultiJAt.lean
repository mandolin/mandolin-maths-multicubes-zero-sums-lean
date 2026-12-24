import D6SourceMultiCols
import D6SourceMultiXPow
import D6Tag1LiteralJacBorder
import D6Tag1LiteralPD
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open D6Tag1ActualUpperPorts D6LiteralTapes Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT GammaUpperProductionCore GammaActualQuotientMul
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (I) A
noncomputable def genericJAt (d : I→A) (f : Fin 34→PT) {n : Nat} (hn : n=33)
    (M : Matrix (Fin n) (Fin n) PT) (p : Fin n→PT)
    {w : Nat} (a : Fin (w+1)→PT) (j : Nat) : PT :=
  literalJacPort d M
    (fun i=>genericXPow d f a j (Fin.cast hn i))
    (fun i=> if i.val=0 then pConst 1 else pConst 0)
    p (genericPhiY d p (genericCols d f (genericShortReadTape a 33) hn))
theorem genericJAt_value (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (Ef : Fin 9→PT) (e : Fin 9→PT)
    (hD : (crtTapePoly φ d D).Monic) (hD9 : (crtTapePoly φ d D).natDegree=9)
    (f : Fin 34→PT) (hf : (crtTapePoly φ d f).Monic) (hn : (crtTapePoly φ d f).natDegree=33)
    (α : AdjoinRoot (crtTapePoly φ d f)) (M : Matrix (Fin (crtTapePoly φ d f).natDegree) (Fin (crtTapePoly φ d f).natDegree) PT)
    (p : Fin (crtTapePoly φ d f).natDegree→PT) (hM : M.map (value φ d)=alphaMatrix (crtTapePoly φ d f) hf α)
    {w : Nat} (a : Fin (w+1)→PT) (hw : w<33) (j : Nat) :
    value φ d (genericJAt d f hn M p a j)=
      jacActual (crtTapePoly φ d f) hf α (value φ d ∘ p) (mk (crtTapePoly φ d f) (crtTapePoly φ d a))
      ((mk (crtTapePoly φ d f) (crtTapePoly φ d a))^(j+1)) := by
  let F := crtTapePoly φ d f
  let aK := mk F (crtTapePoly φ d a)
  have ha : crtTapePoly φ d (genericShortReadTape a 33)=crtTapePoly φ d a := by
    apply crtTapePoly_eq_of_coeffs φ d
    · exact (general_bank_poly_deg φ d a).trans_lt hw
    · intro i
      exact generalBankTape_coeff φ d a i.val
  have hy := genericCols_read φ d hd D f Ef (genericShortReadTape a 33) e hD hD9 hf hn
  rw [ha] at hy
  have hx : value φ d ∘ (fun i : Fin F.natDegree=>genericXPow d f a j (Fin.cast hn i)) =
      (powerBasisAux' hf).repr (aK^(j+1)) := by
    funext i
    rw [←genericXPow_read φ d hd f hf hn a hw j]
    have hh : (crtTapePoly φ d (genericXPow d f a j)).degree<F.degree := by
      rw [degree_eq_natDegree hf.ne_zero,hn]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast (general_bank_poly_deg φ d (genericXPow d f a j)).trans_lt (by decide : 32<33))
    have hr := genericShortReadTape_repr φ d F hf (genericXPow d f a j) hh i
    unfold genericShortReadTape generalBankTape at hr
    rw [dif_pos (show i.val<33 from (Fin.cast hn i).isLt)] at hr
    exact hr
  have h1 : value φ d ∘ (fun i : Fin F.natDegree=>if i.val=0 then pConst 1 else pConst 0) =
      (powerBasisAux' hf).repr (1:AdjoinRoot F) := by
    funext i
    rw [true_repr_one F hf hn i]
    change value φ d (if i.val=0 then pConst 1 else pConst 0)=_
    by_cases hi : i.val=0 <;> simp [hi,Fin.ext_iff,value_const]
  rw [genericJAt,literalJac_value φ d hd,hM,hx,h1,genericPhiY_read φ d hd,hy]
  rfl
#print axioms genericJAt_value
end AtlasD6SourceMultiCRT



