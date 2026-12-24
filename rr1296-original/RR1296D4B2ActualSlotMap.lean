import RR1296D4B2ActualUpperBankPolynomial
namespace RR1296D4B2ActualSlotMap
open Polynomial Matrix GammaActualUpperRemainders GammaActualUpperCoeffMatrix GammaActualUpperSlots GammaActualUpperFinalChain
variable {K L:Type*}[CommRing K][Nontrivial K][CommRing L][Nontrivial L]
lemma actual_iterateRows_map (φ:K→+*L)(D f E v e:K[X])(hD:D.Monic)(n:Nat):
 ((iterateRows D f E v e n).1.map φ,(iterateRows D f E v e n).2.map φ)=iterateRows (D.map φ) (f.map φ) (E.map φ) (v.map φ) (e.map φ) n := by
 induction n with
 | zero => rfl
 | succ n ih =>
  have H1:=congrArg Prod.fst ih
  have H2:=congrArg Prod.snd ih
  simp only [iterateRows,GammaActualUpperRemainders.row,error,Polynomial.map_sub,Polynomial.map_mul,map_X,map_C,map_modByMonic φ hD]
  rw [←H1,←H2,coeff_map]
lemma actual_slotDet_map (φ:K→+*L)(D f E v e:K[X])(hD:D.Monic):
 φ (slotDet D f E v e)=slotDet (D.map φ) (f.map φ) (E.map φ) (v.map φ) (e.map φ) := by
 unfold slotDet
 rw [RingHom.map_det]
 congr 1
 ext i j
 cases i with
 | inl a =>
   simp only [slotN,actualN,Matrix.map_apply,Sum.elim_inl]
   have H:=congrArg Prod.snd (actual_iterateRows_map φ D f E v e hD (slotCol j).val)
   rw [←H,coeff_map];rfl
 | inr a =>
   simp only [slotN,actualN,Matrix.map_apply,Sum.elim_inr]
   have H:=congrArg Prod.fst (actual_iterateRows_map φ D f E v e hD (slotCol j).val)
   rw [←H,coeff_map];rfl
#print axioms actual_slotDet_map
end RR1296D4B2ActualSlotMap



