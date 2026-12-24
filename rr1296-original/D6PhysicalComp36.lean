import D6PhysicalProjectionZ
import D6ActualLowerJoined
set_option linter.all false
namespace D6PhysicalComp36
open Polynomial D6LiteralTapes D6FormalActualPorts
variable {A K : Type*} [CommRing A] [Field K]
local notation "PT" => Port (Fin 364) A
def htTape (eps : PT) : Fin 2→PT := ![pMul (pConst 2) eps,pConst 36]
def cpStep (d : Fin 364→A) (e v : PT) {n : Nat} (y : Fin n→PT) (k : Fin (n+1)) : PT :=
  let w:=mulTape d y (htTape e) k.val
  if k.val=0 then pAdd d w v else w
def cpTape (d : Fin 364→A) (e : PT) :
    (n : Nat) → (Fin (n+1)→PT) → Fin (n+1)→PT
  | 0,a => a
  | n+1,a => cpStep d e (a 0) (cpTape d e n (fun k=>a k.succ))
theorem cpStep_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (e v : PT) {n : Nat} (y : Fin n→PT) :
    polyOf (value φ d ∘ cpStep d e v y)=
      polyOf (value φ d ∘ y)*(C (2*value φ d e)+36*X)+C (value φ d v) := by
  have he : polyOf (value φ d ∘ htTape e)=(C (2*value φ d e)+36*X) := by
    simp [htTape,polyOf,Fin.sum_univ_succ,value_const,value_mul,map_ofNat,C_ofNat]
  rw [←he]
  ext k
  rw [polyOf_coeff,coeff_add,←mulTape_coeff φ d hd y (htTape e),coeff_C]
  by_cases hk:k<n+1
  · rw [dif_pos hk]
    by_cases h:k=0 <;> simp [h,cpStep,value_add φ d _ _ hd]
  · rw [dif_neg hk,if_neg (by omega)]
    rw [add_zero,mulTape_value φ d hd]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hh : i.val+j.val≠k := by omega
    rw [if_neg hh]
theorem poly_tape_succ {n : Nat} (u : Fin (n+2)→K) :
    polyOf u=C (u 0)+X*polyOf (fun k=>u (Fin.succ k)) := by
  unfold polyOf
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ]
  ring
theorem cpTape_exact (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (e : PT) (n : Nat) (a : Fin (n+1)→PT) :
    polyOf (value φ d ∘ cpTape d e n a)=
       GammaActualLowerTerminal.change36 (value φ d e) (polyOf (value φ d ∘ a)) := by
  induction n with
  | zero => simp [cpTape,polyOf]
  | succ n ih =>
    rw [cpTape,cpStep_value φ d hd,ih,poly_tape_succ (value φ d ∘ a)]
    simp only [Function.comp,Function.comp_apply,map_add,map_mul,GammaActualLowerTerminal.change36_X,
      GammaActualLowerTerminal.change36_C]
    have hc : (value φ d ∘ (fun k : Fin (n+1)=>a k.succ))=(fun k=>value φ d (a k.succ)) := rfl
    rw [hc]
    ring
#print axioms cpTape_exact
end D6PhysicalComp36


namespace D6PhysicalComp36
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalProjectionCenters
variable {A K : Type*} [CommRing A] [Field K]
local notation "PT" => Port (Fin 364) A
def rescaleD (d : Fin 364→A) (eps h : PT) (D0 : Fin 10→PT) (k : Fin 9) : PT :=
  pMul (pPow h 18) (cpTape d eps 9 D0 ⟨k.val,by omega⟩)
def rescaleZ (d : Fin 364→A) (eps h : PT) (Z : Fin 9→PT) (k : Fin 9) : PT :=
  pMul (pMul (pConst 81) (pPow h 5)) (cpTape d eps 8 Z k)
theorem tap_scale (φ : A→+*K) (d : Fin 364→A) (s : PT) (a : Fin 9→PT) :
    tap φ d (fun k=>pMul s (a k))=C (value φ d s)*tap φ d a := by
  ext k
  by_cases hk:k<9
  · simp [tap,polyOf_coeff,hk,coeff_C_mul,value_mul]
  · simp [tap,polyOf_coeff,hk,coeff_C_mul]
theorem actual_shared_cp_inputs (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (eps h : PT) (D0 : Fin 10→PT) (Z : Fin 9→PT) :
    (tap φ d (rescaleD d eps h D0)+X^9=
      (C (value φ d h))^18*
        (GammaActualLowerTerminal.change36 (value φ d eps) (polyOf (value φ d ∘ D0))-
          C (value φ d (cpTape d eps 9 D0 9))*X^9)+X^9) ∧
    (tap φ d (rescaleZ d eps h Z)=
      (81*(C (value φ d h))^5)*GammaActualLowerTerminal.change36 (value φ d eps) (tap φ d Z)) := by
  have ht :
      tap φ d (fun k=>cpTape d eps 9 D0 ⟨k.val,by omega⟩)=
      polyOf (value φ d ∘ cpTape d eps 9 D0)-C (value φ d (cpTape d eps 9 D0 9))*X^9 := by
    ext k
    rcases lt_trichotomy k 9 with h0|rfl|h0
    · have hh:k<10:=by omega
      simp [tap,polyOf_coeff,h0,hh,coeff_sub,coeff_C_mul,coeff_X_pow,ne_of_lt h0,Ne.symm (ne_of_lt h0)]
    · simp [tap,polyOf_coeff,coeff_sub,coeff_C_mul,coeff_X_pow]
    · have hh:¬k<10:=by omega
      simp [tap,polyOf_coeff,not_lt_of_ge h0.le,hh,coeff_sub,coeff_C_mul,coeff_X_pow,ne_of_lt h0,ne_of_gt h0]
  constructor
  · unfold rescaleD
    rw [tap_scale,ht,cpTape_exact φ d hd,value_pow,map_pow]
  · unfold rescaleZ
    rw [tap_scale,value_mul,value_const,map_ofNat,value_pow,map_mul,map_pow,C_ofNat]
    unfold tap
    exact congrArg (fun f=> (81*(C (value φ d h))^5)*f) (cpTape_exact φ d hd eps 8 Z)
#print axioms actual_shared_cp_inputs
end D6PhysicalComp36

namespace D6PhysicalComp36
open Polynomial D6LiteralTapes D6FormalActualPorts
variable {A K : Type*} [CommRing A] [Field K]
local notation "PT" => Port (Fin 364) A
theorem cpStep_high (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (eps v : PT) (n : Nat) (y : Fin (n+1)→PT) :
    value φ d (cpStep d eps v y (Fin.last (n+1)))=value φ d (y (Fin.last n))*36 := by
  have hn : n+1≠0 := by omega
  simp only [cpStep,Fin.val_last,if_neg hn]
  rw [mulTape_value φ d hd]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp [Fin.sum_univ_two,htTape,value_const,map_ofNat]
  · intro i hi hi'
    have hh : i.val < n := by
      have hne : i.val≠n := fun h=>hi' (Fin.ext h)
      have hi := i.isLt
      omega
    have h0:i.val+0≠n+1 := by omega
    have h1:i.val+1≠n+1 := by omega
    simp [Fin.sum_univ_two,h0,h1,show i.val≠n by omega,show i.val≠n+1 by omega]
  · simp
theorem cpTape_high (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (eps : PT) (n : Nat) (a : Fin (n+1)→PT) :
    value φ d (cpTape d eps n a (Fin.last n))=value φ d (a (Fin.last n))*36^n := by
  induction n with
  | zero => simp [cpTape]
  | succ n ih =>
    rw [cpTape,cpStep_high φ d hd,ih,pow_succ]
    simp [Fin.succ_last,mul_assoc]
#print axioms cpTape_high
end D6PhysicalComp36


namespace D6PhysicalComp36
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalProjectionCenters
variable {A K : Type*} [CommRing A] [Field K]
local notation "PT" => Port (Fin 364) A
theorem actual_rescale_centered_DY
    (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (eps h : PT) (D0 : Fin 10→PT) (Z : Fin 9→PT)
    (hTop : D0 (Fin.last 9)=pConst 1)
    (hx : d 241=raw 241+raw 242*q) (hy : d 252=raw 252+raw 253*q) :
    let Ds:=rescaleD d eps h D0
    let Ys:=rescaleZ d eps h Z
    let xd:=fun k=>centerD d raw q k (Ds k)
    let yy:=fun k=>centerY d raw q k (Ys k)
    let g:=GammaActualLowerTerminal.change36 (value φ d eps)
    tap φ d (fun k=>(xd k).1)+X^9=
      (C (value φ d h))^18*(g (polyOf (value φ d ∘ D0))-36^9*X^9)+X^9+
        C (φ q)*tap φ d (fun k=>(xd k).2) ∧
    tap φ d (fun k=>(yy k).1)=
      81*(C (value φ d h))^5*g (tap φ d Z)+
        C (φ q)*tap φ d (fun k=>(yy k).2) := by
  dsimp only
  have T := cpTape_high φ d hd eps 9 D0
  rw [hTop,value_const,map_one,one_mul] at T
  have hT : value φ d (cpTape d eps 9 D0 9)=36^9 := T
  have ss := actual_shared_cp_inputs φ d hd eps h D0 Z
  rw [hT,map_pow,C_ofNat] at ss
  let d0:=rescaleD d eps h D0
  let y0:=rescaleZ d eps h Z
  have ex := tap_center φ d q (fun k=>(centerD d raw q k (d0 k)).1) d0
    (fun k=>(centerD d raw q k (d0 k)).2)
    (fun k=>physical_session_center φ d hd 241 (d0 k) q _ _ _ hx)
  have ey := tap_center φ d q (fun k=>(centerY d raw q k (y0 k)).1) y0
    (fun k=>(centerY d raw q k (y0 k)).2)
    (fun k=>physical_session_center φ d hd 252 (y0 k) q _ _ _ hy)
  change (tap φ d (fun k=>(centerD d raw q k (d0 k)).1)+X^9=_) ∧
    (tap φ d (fun k=>(centerY d raw q k (y0 k)).1)=_)
  rw [ex,ey]
  constructor
  · calc
      _ = (tap φ d d0+X^9)+C (φ q)*tap φ d (fun k=>(centerD d raw q k (d0 k)).2) := by ac_rfl
      _ = _ := by rw [ss.1]
  · rw [ss.2]
#print axioms actual_rescale_centered_DY
end D6PhysicalComp36

