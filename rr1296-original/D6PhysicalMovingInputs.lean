import D6PhysicalCenteredH0
import D6Tag1ColsSupportBridge
import Mathlib.Data.Fin.VecNotation
set_option linter.all false
namespace D6PhysicalMovingInputs
open Polynomial D6FormalActualPorts D6LiteralTapes
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
abbrev P := Port (Fin 364) A
def invFixed (d raw : Fin 364→A) (q : A) (j j1 : Fin 364) (x : P (A:=A)) :=
  physInv d j x (raw j) (raw j1)
def y1Inv (d raw : Fin 364→A) (q : A) (y : P (A:=A)) := invFixed d raw q 167 168 y
def x2Inv (d raw : Fin 364→A) (q : A) (x : P (A:=A)) := invFixed d raw q 169 170 x
def y3Inv (d raw : Fin 364→A) (q : A) (y : P (A:=A)) := invFixed d raw q 171 172 (pAdd d y (pConst 2))
def f3Value (d raw : Fin 364→A) (q : A) (y : P (A:=A)) :=
  pAdd d (pConst 1) (pNeg (pMul (pConst 4) (y3Inv d raw q y).1))
def f3Inv (d raw : Fin 364→A) (q : A) (y : P (A:=A)) := invFixed d raw q 173 174 (f3Value d raw q y)
def dt0 (y : P (A:=A)) : Fin 4→P (A:=A) :=
  ![pMul (pConst 8) y,pConst 0,pConst 0,pConst 1]
def dt1 (d raw : Fin 364→A) (q : A) (y : P (A:=A)) : Fin 4→P (A:=A) :=
  ![pMul (pConst 8) (y1Inv d raw q y).1,pConst 0,pConst 0,pConst 1]
def dt2 (y : P (A:=A)) : Fin 7→P (A:=A) :=
  ![pConst 64,pConst 0,pConst 0,pMul (pConst 16) y,pConst 0,pConst 0,pConst 1]
def dt3 (d raw : Fin 364→A) (q : A) (y : P (A:=A)) : Fin 7→P (A:=A) :=
  ![pMul (pConst (-64)) (f3Value d raw q y),pConst 0,pConst 0,pConst 0,pConst 0,pConst 0,pConst 1]
theorem physical_moving_167_174 (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀k,φ (d k)≠0)
    (q : A) (y1 x2 y3 : P (A:=A))
    (h167 : d 167=raw 167*y1.num+raw 168*q)
    (h169 : d 169=raw 169*x2.num+raw 170*q)
    (h171 : d 171=raw 171*(pAdd d y3 (pConst 2)).num+raw 172*q)
    (h173 : d 173=raw 173*(f3Value d raw q y3).num+raw 174*q) :
    let p1:=y1Inv d raw q y1
    let p2:=x2Inv d raw q x2
    let p3:=y3Inv d raw q y3
    let p4:=f3Inv d raw q y3
    let f:=value φ d (f3Value d raw q y3)
    value φ d p1.1*value φ d y1=1+φ q*value φ d p1.2 ∧
    value φ d p2.1*value φ d x2=1+φ q*value φ d p2.2 ∧
    value φ d p3.1*(value φ d y3+2)=1+φ q*value φ d p3.2 ∧
    f=1-4*value φ d p3.1 ∧
    value φ d p4.1*f=1+φ q*value φ d p4.2 := by
  dsimp only
  have h3 := physical_session_inverse φ d hd 171 _ q _ _ h171
  rw [value_add φ d _ _ hd,value_const,map_ofNat] at h3
  refine ⟨physical_session_inverse φ d hd 167 _ q _ _ h167,
    physical_session_inverse φ d hd 169 _ q _ _ h169,h3,?_,
    physical_session_inverse φ d hd 173 _ q _ _ h173⟩
  simp [f3Value,value_add φ d _ _ hd,value_const,value_neg,value_mul,map_ofNat,sub_eq_add_neg]
theorem physical_moving_D_tapes (φ : A→+*K) (d raw : Fin 364→A) (q : A)
    (y0 y1 y2 y3 : P (A:=A)) :
    polyOf (value φ d ∘ dt0 y0)=X^3+C (8*value φ d y0) ∧
    polyOf (value φ d ∘ dt1 d raw q y1)=X^3+C (8*value φ d (y1Inv d raw q y1).1) ∧
    polyOf (value φ d ∘ dt2 y2)=X^6+C (16*value φ d y2)*X^3+64 ∧
    polyOf (value φ d ∘ dt3 d raw q y3)=X^6-C (64*value φ d (f3Value d raw q y3)) := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    (simp [polyOf,dt0,dt1,dt2,dt3,Fin.sum_univ_succ,value_const,value_mul,map_ofNat, map_neg] <;> ring)
#print axioms physical_moving_167_174
#print axioms physical_moving_D_tapes
end D6PhysicalMovingInputs


namespace D6PhysicalMovingInputs
open Polynomial D6FormalActualPorts D6LiteralTapes
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
def coefficientD (d raw : Fin 364→A) (q : A) (y0 y1 y2 y3 : P (A:=A)) (j : Fin 4) :
    Nat→P (A:=A) :=
  if j.val=0 then padded (List.ofFn (dt0 y0))
  else if j.val=1 then padded (List.ofFn (dt1 d raw q y1))
  else if j.val=2 then padded (List.ofFn (dt2 y2))
  else padded (List.ofFn (dt3 d raw q y3))
noncomputable def movingDmath (φ : A→+*K) (d raw : Fin 364→A) (q : A)
    (y0 y1 y2 y3 : P (A:=A)) (j : Fin 4) : K[X] :=
  if j.val=0 then X^3+C (8*value φ d y0)
  else if j.val=1 then X^3+C (8*value φ d (y1Inv d raw q y1).1)
  else if j.val=2 then X^6+C (16*value φ d y2)*X^3+64
  else X^6-C (64*value φ d (f3Value d raw q y3))
theorem value_padded_polyOf (φ : A→+*K) (d : Fin 364→A) {n : Nat}
    (a : Fin n→P (A:=A)) (k : Nat) :
    value φ d (padded (List.ofFn a) k)=(polyOf (value φ d ∘ a)).coeff k := by
  rw [polyOf_coeff]
  by_cases h : k < n
  · rw [dif_pos h]
    have H : k < (List.ofFn a).length := by simpa
    simp only [Function.comp_apply,padded,List.getElem?_eq_getElem H,Option.getD_some,List.getElem_ofFn]
  · rw [dif_neg h]
    have H : (List.ofFn a).length≤k := by simpa using Nat.le_of_not_gt h
    simp [Function.comp_apply,padded,List.getElem?_eq_none H,value_const]
theorem actual_four_D_source (φ : A→+*K) (d raw : Fin 364→A) (q : A)
    (y0 y1 y2 y3 : P (A:=A)) (j : Fin 4) (k : Nat) :
    value φ d (coefficientD d raw q y0 y1 y2 y3 j k)=
      (movingDmath φ d raw q y0 y1 y2 y3 j).coeff k := by
  obtain ⟨h0,h1,h2,h3⟩ := physical_moving_D_tapes φ d raw q y0 y1 y2 y3
  fin_cases j
  · change value φ d (padded (List.ofFn (dt0 y0)) k)=(X^3+C (8*value φ d y0)).coeff k
    rw [value_padded_polyOf,h0]
  · change value φ d (padded (List.ofFn (dt1 d raw q y1)) k)=(X^3+C (8*value φ d (y1Inv d raw q y1).1)).coeff k
    rw [value_padded_polyOf,h1]
  · change value φ d (padded (List.ofFn (dt2 y2)) k)=(X^6+C (16*value φ d y2)*X^3+64).coeff k
    rw [value_padded_polyOf,h2]
  · change value φ d (padded (List.ofFn (dt3 d raw q y3)) k)=(X^6-C (64*value φ d (f3Value d raw q y3))).coeff k
    rw [value_padded_polyOf,h3]
#print axioms actual_four_D_source
end D6PhysicalMovingInputs


namespace D6PhysicalMovingInputs
open Polynomial D6FormalActualPorts D6LiteralAdjMV
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
theorem monic_rejoin (D : K[X]) (n : Nat) (hm : D.Monic) (hD : D.natDegree=n) :
    D=pref D.coeff n+X^n := by
  ext k
  rw [coeff_add,pref_coeff,coeff_X_pow]
  rcases lt_trichotomy k n with h|rfl|h
  · simp [h,ne_of_lt h,Ne.symm (ne_of_lt h)]
  · simpa [hD] using hm.coeff_natDegree
  · have hz : D.coeff k=0 := coeff_eq_zero_of_natDegree_lt (hD ▸ h)
    simp [hz,not_lt_of_ge h.le,ne_of_lt h,ne_of_gt h]
theorem monic_lead_shape (r : K[X]) (m : Nat) (h : r.degree < m) :
    (X^m+r).Monic ∧ (X^m+r).natDegree=m := by
  refine ⟨monic_X_pow_add h,?_⟩
  have hd : (X^m:K[X]).degree=m := degree_X_pow m
  rw [natDegree_add_eq_left_of_degree_lt (hd ▸ h),natDegree_X_pow]
theorem moving_literal_monic_degree (φ : A→+*K) (d raw : Fin 364→A) (q : A)
    (y0 y1 y2 y3 : P (A:=A)) (j : Fin 4) :
    let D:=movingDmath φ d raw q y0 y1 y2 y3 j
    D.Monic ∧ D.natDegree=tag1SupportDegree j+1 := by
  fin_cases j
  · change (X^3+C (8*value φ d y0)).Monic ∧ (X^3+C (8*value φ d y0)).natDegree=3
    exact monic_lead_shape _ 3 (by
      rw [degree_lt_iff_coeff_zero]
      intro n hn
      have hh:n≠0 := by omega
      simp [coeff_C,hh])
  · change (X^3+C (8*value φ d (y1Inv d raw q y1).1)).Monic ∧
      (X^3+C (8*value φ d (y1Inv d raw q y1).1)).natDegree=3
    exact monic_lead_shape _ 3 (by
      rw [degree_lt_iff_coeff_zero]
      intro n hn
      have hh:n≠0 := by omega
      simp [coeff_C,hh])
  · let r : K[X] := C (16*value φ d y2)*X^3+64
    have h : r.degree < ↑(6:Nat) := by
      rw [degree_lt_iff_coeff_zero]
      intro n hn
      have h0:n≠0:=by omega
      have h3:3≠n:=by omega
      change ((C (16*value φ d y2)*X^3+C 64):K[X]).coeff n=0
      rw [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
      simp [h0,h3,Ne.symm h3]
    change (X^6+C (16*value φ d y2)*X^3+64).Monic ∧
      (X^6+C (16*value φ d y2)*X^3+64).natDegree=6
    simpa only [r,add_assoc] using monic_lead_shape r 6 h
  · change (X^6-C (64*value φ d (f3Value d raw q y3))).Monic ∧
      (X^6-C (64*value φ d (f3Value d raw q y3))).natDegree=6
    rw [sub_eq_add_neg]
    exact monic_lead_shape _ 6 (by
      rw [degree_lt_iff_coeff_zero]
      intro n hn
      have hh:n≠0 := by omega
      simp [coeff_C,hh])
#print axioms moving_literal_monic_degree
end D6PhysicalMovingInputs

