import D6PhysicalTag1SessionFour
import D6FFixedMerged
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
set_option linter.all false
namespace D6LiteralTapes
open Polynomial D6FormalActualPorts
variable {I A K : Type*} [Fintype I] [CommRing A] [Field K]
def terms {n m : Nat} (a : Fin n→Port I A) (b : Fin m→Port I A) (k : Nat) :
    List (Port I A) :=
  (List.ofFn fun i : Fin n =>
    List.ofFn fun j : Fin m => if i.val+j.val=k then pMul (a i) (b j) else pConst 0).flatten
def mulTape (d : I→A) {n m : Nat} (a : Fin n→Port I A) (b : Fin m→Port I A) (k : Nat) : Port I A :=
  (terms a b k).foldl (pAdd d) (pConst 0)
theorem fold_left_value (φ : A→+*K) (d : I→A) (hd : ∀ k,φ (d k)≠0)
    (l : List (Port I A)) (init : Port I A) :
    value φ d (l.foldl (pAdd d) init) = value φ d init+(l.map (value φ d)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih,value_add φ d _ _ hd]
    simp [add_assoc]
theorem mulTape_value (φ : A→+*K) (d : I→A) (hd : ∀ k,φ (d k)≠0)
    {n m : Nat} (a : Fin n→Port I A) (b : Fin m→Port I A) (k : Nat) :
    value φ d (mulTape d a b k)=
      ∑ i : Fin n,∑ j : Fin m, if i.val+j.val=k then value φ d (a i)*value φ d (b j) else 0 := by
  rw [mulTape,fold_left_value φ d hd,value_const,map_zero,zero_add]
  simp only [terms,List.map_flatten,List.map_ofFn,List.sum_flatten,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [value_mul,value_const]
noncomputable def polyOf {n : Nat} (a : Fin n→K) : K[X] := ∑ i,C (a i)*X^i.val
theorem mulTape_coeff (φ : A→+*K) (d : I→A) (hd : ∀ k,φ (d k)≠0)
    {n m : Nat} (a : Fin n→Port I A) (b : Fin m→Port I A) (k : Nat) :
    value φ d (mulTape d a b k)=
    (polyOf (value φ d ∘ a)*polyOf (value φ d ∘ b)).coeff k := by
  rw [mulTape_value φ d hd]
  unfold polyOf
  simp only [Finset.sum_mul,Finset.mul_sum,finsetSum_coeff, Function.comp_apply]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have e : (C (value φ d (a i))*X^i.val)*(C (value φ d (b j))*X^j.val)=
      C (value φ d (a i)*value φ d (b j))*X^(i.val+j.val) := by
    rw [map_mul,pow_add]
    ring
  rw [e,coeff_C_mul,coeff_X_pow]
  by_cases h:i.val+j.val=k
  · simp [h]
  · simp [h,Ne.symm h]
#print axioms mulTape_value
#print axioms mulTape_coeff
end D6LiteralTapes


namespace D6LiteralTapes
open Polynomial D6FormalActualPorts
variable {I A K : Type*} [Fintype I] [CommRing A] [Field K]
theorem left_zero_literal (d : I→A) (p : Port I A) : pAdd d (pConst 0) p=p := by
  cases p
  simp [pAdd,pConst,flat,m]
theorem right_zero_literal (d : I→A) (p : Port I A) : pAdd d p (pConst 0)=p := by
  cases p
  simp [pAdd,pConst,flat,m]
theorem polyOf_coeff {n : Nat} (a : Fin n→K) (k : Nat) :
    (polyOf a).coeff k=if h:k < n then a ⟨k,h⟩ else 0 := by
  classical
  unfold polyOf
  rw [finsetSum_coeff]
  by_cases hk : k < n
  · let j : Fin n := ⟨k,hk⟩
    rw [dif_pos hk,Finset.sum_eq_single j]
    · simp [coeff_C_mul,coeff_X_pow,j]
    · intro i _ hi
      have hh : k≠i.val := fun e=>hi (Fin.ext e.symm)
      simp [coeff_C_mul,coeff_X_pow,hh]
    · simp
  · rw [dif_neg hk]
    apply Finset.sum_eq_zero
    intro i _
    have hh : k≠i.val := by omega
    simp [coeff_C_mul,coeff_X_pow,hh]
theorem full_mul_tape (φ : A→+*K) (d : I→A) (hd : ∀ k,φ (d k)≠0)
    {n m : Nat} (a : Fin n→Port I A) (b : Fin m→Port I A) :
    polyOf (fun i : Fin (n+m-1)=>value φ d (mulTape d a b i.val))=
      polyOf (value φ d ∘ a)*polyOf (value φ d ∘ b) := by
  ext k
  rw [polyOf_coeff,←mulTape_coeff φ d hd]
  by_cases hk : k < n+m-1
  · rw [dif_pos hk]
  · rw [dif_neg hk,mulTape_value φ d hd]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hh : i.val+j.val≠k := by omega
    simp [hh]
#print axioms left_zero_literal
#print axioms full_mul_tape
end D6LiteralTapes


namespace D6LiteralTapes
open Polynomial D6FormalActualPorts
variable {I A K : Type*} [Fintype I] [CommRing A] [Field K]
def Hprefix1 (d : I→A) (H : Fin 7→Port I A) (D0 : Fin 4→Port I A) (i : Fin 10) :=
  mulTape d H D0 i.val
def Hprefix2 (d : I→A) (H : Fin 7→Port I A) (D0 D1 : Fin 4→Port I A) (i : Fin 13) :=
  mulTape d (Hprefix1 d H D0) D1 i.val
def Hprefix3 (d : I→A) (H : Fin 7→Port I A) (D0 D1 : Fin 4→Port I A) (D2 : Fin 7→Port I A) (i : Fin 19) :=
  mulTape d (Hprefix2 d H D0 D1) D2 i.val
def projectionR (d : I→A) (a : Fin 12→Port I A) (b : Fin 10→Port I A) (c : Fin 8→Port I A) (i : Fin 19) :=
  pAdd d (mulTape d b b i.val) (pNeg (mulTape d a c i.val))
theorem tag1_Hprefix_tapes (φ : A→+*K) (d : I→A) (hd : ∀ k,φ (d k)≠0)
    (H : Fin 7→Port I A) (D0 D1 : Fin 4→Port I A) (D2 : Fin 7→Port I A) :
    polyOf (value φ d ∘ Hprefix1 d H D0)=polyOf (value φ d ∘ H)*polyOf (value φ d ∘ D0) ∧
    polyOf (value φ d ∘ Hprefix2 d H D0 D1)=polyOf (value φ d ∘ H)*polyOf (value φ d ∘ D0)*
      polyOf (value φ d ∘ D1) ∧
    polyOf (value φ d ∘ Hprefix3 d H D0 D1 D2)=polyOf (value φ d ∘ H)*polyOf (value φ d ∘ D0)*
      polyOf (value φ d ∘ D1)*polyOf (value φ d ∘ D2) := by
  have h1 := full_mul_tape φ d hd H D0
  have h2 := full_mul_tape φ d hd (Hprefix1 d H D0) D1
  have h3 := full_mul_tape φ d hd (Hprefix2 d H D0 D1) D2
  change polyOf (value φ d ∘ Hprefix1 d H D0)=_ at h1
  change polyOf (value φ d ∘ Hprefix2 d H D0 D1)=_ at h2
  change polyOf (value φ d ∘ Hprefix3 d H D0 D1 D2)=_ at h3
  rw [h1] at h2
  rw [h2] at h3
  exact ⟨h1,h2,h3⟩
theorem tag1_projectionR_tape (φ : A→+*K) (d : I→A) (hd : ∀ k,φ (d k)≠0)
    (a : Fin 12→Port I A) (b : Fin 10→Port I A) (c : Fin 8→Port I A) :
    polyOf (value φ d ∘ projectionR d a b c)=
     (polyOf (value φ d ∘ b))^2-polyOf (value φ d ∘ a)*polyOf (value φ d ∘ c) := by
  have hB := full_mul_tape φ d hd b b
  have hAC := full_mul_tape φ d hd a c
  rw [pow_two,←hB,←hAC]
  ext k
  simp only [polyOf_coeff,coeff_sub]
  by_cases h:k < 19
  · rw [dif_pos h,dif_pos h,dif_pos h]
    simp [projectionR,Function.comp_apply,value_add φ d _ _ hd,value_neg,sub_eq_add_neg]
  · rw [dif_neg h,dif_neg h,dif_neg h,sub_zero]
#print axioms tag1_Hprefix_tapes
#print axioms tag1_projectionR_tape
end D6LiteralTapes


namespace D6LiteralTapes
open Polynomial D6FormalActualPorts GammaActualIntegralFixedHandoff
  GammaActualAllFixedNat GammaActualG7G8
variable {I A K : Type*} [Fintype I] [CommRing A] [Field K] [CharZero K]
def reflected4 (d : I→A) (u : Port I A) : Fin 5→Port I A :=
  ![pMul (pConst 8) (pPow u 2),
    pNeg (pAdd d (pAdd d (pMul (pConst 4) (pPow u 2)) (pMul (pConst 8) u)) (pConst 8)),
    pAdd d (pAdd d (pMul (pConst 2) (pPow u 2)) (pMul (pConst 4) u)) (pConst 8),
    pNeg (pAdd d (pMul (pConst 2) (pPow u 2)) (pMul (pConst 2) u)),
    pConst 1]
def shiftedOne : Fin 2→Port I A := ![pConst (-2),pConst 1]
def H0Tape (d : I→A) (u : Port I A) (k : Fin 7) : Port I A :=
  mulTape d (reflected4 d u) (fun j:Fin 3=>mulTape d shiftedOne shiftedOne j.val) k.val
theorem reflected4_poly (φ : A→+*K) (d : I→A) (hd : ∀k,φ (d k)≠0) (u : Port I A) :
    polyOf (value φ d ∘ reflected4 d u)=reflectX (D (C (value φ d u))) := by
  unfold polyOf reflected4 D
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Function.comp_apply,
     Matrix.cons_val_zero,Matrix.cons_val_succ,value_mul,value_pow,value_const,
     value_add φ d _ _ hd,value_neg,map_pow,map_add,map_mul,map_neg,map_one,map_ofNat,
     reflectX_C,reflectX_X,Fin.sum_univ_zero]
  ring
theorem shiftOne_poly (φ : A→+*K) (d : I→A) :
    polyOf (value φ d ∘ (shiftedOne : Fin 2→Port I A))=(X-2:K[X]) := by
  simp [polyOf,shiftedOne,Fin.sum_univ_succ,value_const,map_ofNat,sub_eq_add_neg,add_comm]
theorem actual_tag1_H0_tape (φ : A→+*K) (d : I→A) (hd : ∀k,φ (d k)≠0) (u : Port I A) (i0 : K) :
    polyOf (value φ d ∘ H0Tape d u)=
      prodH (⟨false,false,false,false,0,0,0,1⟩ : Tag) (value φ d u) i0 := by
  have H := full_mul_tape φ d hd (reflected4 d u)
    (fun j:Fin 3=>mulTape d shiftedOne shiftedOne j.val)
  change polyOf (value φ d ∘ H0Tape d u)=_ at H
  have hG := full_mul_tape φ d hd (shiftedOne : Fin 2→Port I A) (shiftedOne : Fin 2→Port I A)
  rw [H,reflected4_poly φ d hd]
  rw [show polyOf (value φ d ∘ fun j:Fin 3=>mulTape d shiftedOne shiftedOne j.val)
    = polyOf (value φ d ∘ shiftedOne)*polyOf (value φ d ∘ shiftedOne) from hG,shiftOne_poly]
  unfold prodH
  norm_num [flag,Tag.l,Tag.d,GammaActualFixedStartJoined.labell,GammaActualFixedStartJoined.labelh,GammaActualFixedStartJoined.labelD,GammaFixedSupportCoprime.g9,pow_two]
#print axioms actual_tag1_H0_tape
end D6LiteralTapes

