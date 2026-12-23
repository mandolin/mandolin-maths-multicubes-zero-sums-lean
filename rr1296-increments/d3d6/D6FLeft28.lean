
import D6SameRawLane
import Mathlib.Algebra.Polynomial.Div
import D6FixedG78
namespace GammaActualFixedOneReplay
open Polynomial AdjoinRoot GammaActualKxLane GammaActualKxUnified
variable {L : Type*} [Field L] [CharZero L]
noncomputable def lit0 : Expr L := .lit ⟨fun _=>0,0⟩
def subE (x y : Expr L) : Expr L := .plus x (.neg y)
def monicRow (D : ℕ→Expr L) (d q : ℕ) (src : ℕ→Expr L) (i : ℕ) : Expr L :=
   if q ≤ i then subE (src i) (.times (src (d+q)) (D (i-q))) else src i
def reverseRun (D : ℕ→Expr L) (d : ℕ) (src : ℕ→Expr L) : ℕ→ℕ→Expr L
  | 0 => src
  | n+1 => monicRow D d n (reverseRun D d src n)
-- Actual monic long division traverses high degree to low, not the forward
-- schedule above.  The explicit remaining-count recursion fixes that order.
def actualDV (D : ℕ→Expr L) (d : ℕ) (src : ℕ→Expr L) : ℕ→ℕ→Expr L
  | 0 => src
  | n+1 => actualDV D d (monicRow D d n src) n
theorem eval_zero (lit : Pair L→L) (hl : lit ⟨fun _=>0,0⟩=0) :
    (lit0 : Expr L).eval lit=0 := hl
theorem monicRow_eval (lit : Pair L→L) (D src : ℕ→Expr L) (d q i : ℕ) :
    (monicRow D d q src i).eval lit =
      if q ≤ i then (src i).eval lit-(src (d+q)).eval lit*(D (i-q)).eval lit else (src i).eval lit := by
  unfold monicRow
  split <;> simp [subE,Expr.eval,sub_eq_add_neg]

noncomputable def stepP (D P : L[X]) (d n : ℕ) : L[X] := P-C (P.coeff (d+n))*X^n*D
noncomputable def actualDVP (D P : L[X]) (d : ℕ) : ℕ→L[X]
  | 0 => P
  | n+1 => actualDVP D (stepP D P d n) d n
theorem stepP_coeff (D P : L[X]) (d q i : ℕ) :
    (stepP D P d q).coeff i =
      if q ≤ i then P.coeff i-P.coeff (d+q)*D.coeff (i-q) else P.coeff i := by
  unfold stepP
  rw [coeff_sub, mul_assoc, coeff_C_mul]
  rw [coeff_X_pow_mul']
  by_cases H : q ≤ i <;> simp [H]
theorem actualDV_eval (lit : Pair L→L) (D src : ℕ→Expr L) (d n : ℕ) (D0 P0 : L[X])
    (hD : ∀j,(D j).eval lit=D0.coeff j) (hP : ∀j,(src j).eval lit=P0.coeff j) (i : ℕ) :
    (actualDV D d src n i).eval lit=(actualDVP D0 P0 d n).coeff i := by
  induction n generalizing src P0 with
  | zero => exact hP i
  | succ n ih =>
    exact ih (monicRow D d n src) (stepP D0 P0 d n) (fun j=>by rw [monicRow_eval,stepP_coeff,hP,hP,hD])

theorem stepP_lower (D P : L[X]) (d n : ℕ) (hD : D.Monic) (hd : D.natDegree=d)
    (hP : P.degree≤((d+n : ℕ):WithBot ℕ)) : (stepP D P d n).degree<((d+n : ℕ):WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  have jn : n≤j := by omega
  rw [stepP_coeff,if_pos jn]
  rcases eq_or_lt_of_le hj with rfl|hgt
  · rw [show d+n-n=d by omega,←hd,coeff_natDegree,hD,mul_one,sub_self]
  · have h1 : P.coeff j=0 := coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hP (WithBot.coe_lt_coe.mpr hgt))
    have h2 : D.coeff (j-n)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h1,h2,mul_zero,sub_zero]

theorem actualDVP_degree (D P : L[X]) (d n : ℕ) (hm : D.Monic) (hd : D.natDegree=d)
    (hP : P.degree<((d+n : ℕ):WithBot ℕ)) : (actualDVP D P d n).degree<d := by
  induction n generalizing P with
  | zero => simpa only [Nat.add_zero,actualDVP] using hP
  | succ n ih =>
    have hP' : P.degree≤(↑(d+n):WithBot ℕ) := by
      by_cases hp0 : P=0
      · simp [hp0]
      · rw [degree_eq_natDegree hp0] at hP ⊢
        have hh : P.natDegree < d + (n+1) := WithBot.coe_lt_coe.mp hP
        have hu : P.natDegree ≤ d + n := by omega
        exact (WithBot.coe_le_coe (α:=ℕ)).2 hu
    exact ih _ (stepP_lower D P d n hm hd hP')

theorem actualDVP_mk (D P : L[X]) (d n : ℕ) :
    mk D (actualDVP D P d n)=mk D P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    change mk D (actualDVP D (stepP D P d n) d n)=_
    rw [ih]
    simp [stepP,map_sub,map_mul,mk_self]

theorem actualDVP_mod (D P : L[X]) (d n : ℕ) (hm : D.Monic) (hd : D.natDegree=d)
    (hP : P.degree<((d+n : ℕ):WithBot ℕ)) : actualDVP D P d n=P%ₘ D := by
  have hh := congrArg (AdjoinRoot.modByMonicHom hm) (actualDVP_mk D P d n)
  simp only [AdjoinRoot.modByMonicHom_mk] at hh
  rw [(modByMonic_eq_self_iff hm).2] at hh
  · exact hh
  · rw [degree_eq_natDegree hm.ne_zero,hd]
    exact actualDVP_degree D P d n hm hd hP

#print axioms GammaActualFixedOneReplay.actualDV_eval
#print axioms GammaActualFixedOneReplay.actualDVP_mod
theorem actual_same_remainder_q_pull (D src : ℕ→Expr L) (d n k : ℕ)
    (q u0 i0 eu ei u i w : L)
    (hU0 : u0^3=2+q*eu) (hI0 : i0^2= -1+q*ei)
    (hu : u^3=2) (hi : i^2= -1) (hW : w^3=1) (hw : w≠1)
    (D0 P0 : L[X]) (hm0 : D0.Monic) (hd0 : D0.natDegree=d)
    (hp0 : P0.degree<((d+n : ℕ):WithBot ℕ))
    (hD0 : ∀j,(D j).eval (fun x=>x.ev u0 i0 q)=D0.coeff j)
    (hP0 : ∀j,(src j).eval (fun x=>x.ev u0 i0 q)=P0.coeff j)
    (hZero : ∀ a b : L, (a=u ∨ a=u*w ∨ a=u*w^2) → (b=i ∨ b= -i) →
      ∃ Da Pa : L[X], Da.Monic ∧ Da.natDegree=d ∧
        Pa.degree<((d+n : ℕ):WithBot ℕ) ∧
        (∀j,(D j).eval (fun x=>value a b x.c)=Da.coeff j) ∧
        (∀j,(src j).eval (fun x=>value a b x.c)=Pa.coeff j) ∧
        (Pa%ₘ Da).coeff k=0) :
    (P0%ₘ D0).coeff k=q*((actualDV D d src n k).replay u0 i0 q eu ei).e := by
  rw [←actualDVP_mod D0 P0 d n hm0 hd0 hp0,
    ←actualDV_eval (fun x=>x.ev u0 i0 q) D src d n D0 P0 hD0 hP0 k]
  have H (a b : L) (ha : a=u ∨ a=u*w ∨ a=u*w^2) (hb : b=i ∨ b= -i) :
        (actualDV D d src n k).eval (fun x=>value a b x.c)=0 := by
    obtain ⟨Da,Pa,hm,hd,hp,haD,haP,hz⟩ := hZero a b ha hb
    rw [actualDV_eval _ _ _ _ _ Da Pa haD haP, actualDVP_mod _ _ _ _ hm hd hp]
    exact hz
  exact actual_same_expression_q_pull _ q u0 i0 eu ei u i w hU0 hI0 hu hi hW hw
    (H u i (Or.inl rfl) (Or.inl rfl)) (H u (-i) (Or.inl rfl) (Or.inr rfl))
    (H (u*w) i (Or.inr (Or.inl rfl)) (Or.inl rfl))
    (H (u*w) (-i) (Or.inr (Or.inl rfl)) (Or.inr rfl))
    (H (u*w^2) i (Or.inr (Or.inr rfl)) (Or.inl rfl))
    (H (u*w^2) (-i) (Or.inr (Or.inr rfl)) (Or.inr rfl))
#print axioms GammaActualFixedOneReplay.actual_same_remainder_q_pull

noncomputable def actualTake (src : ℕ→Expr L) (t : ℕ) : ℕ→Expr L :=
  fun k=>if k<t then src k else lit0

noncomputable def actualCut (p : L[X]) (t : ℕ) : L[X] :=
  ∑ k:Fin t, C (p.coeff k.val)*X^k.val
theorem actualCut_deg (p : L[X]) (t : ℕ) : (actualCut p t).degree<t := by
  unfold actualCut
  exact degree_sum_fin_lt _
theorem actualCut_coeff (p : L[X]) (t k : ℕ) :
    (actualCut p t).coeff k = if k<t then p.coeff k else 0 := by
  unfold actualCut
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k<t
  · let j : Fin t := ⟨k,hk⟩
    change (∑ i:Fin t, if j.val=i.val then p.coeff i.val else 0) =
      if k<t then p.coeff k else 0
    simp only [Fin.val_eq_val,Finset.sum_ite_eq,Finset.mem_univ,if_true,if_pos hk]
    rfl
  · have hj : ∀ j : Fin t, k≠j.val := fun j H=>hk (H.symm ▸ j.isLt)
    simp [hk,hj]
theorem actualTake_eval (lit : Pair L→L) (h0 : lit ⟨fun _=>0,0⟩=0)
    (src : ℕ→Expr L) (P : L[X]) (hP : ∀ k,(src k).eval lit=P.coeff k) (t k : ℕ) :
    (actualTake src t k).eval lit=(actualCut P t).coeff k := by
  rw [actualCut_coeff]
  unfold actualTake
  by_cases h : k<t
  · rw [if_pos h,if_pos h,hP]
  · rw [if_neg h,if_neg h,eval_zero _ h0]

theorem actual_left_28 (lit : Pair L→L) (h0 : lit ⟨fun _=>0,0⟩=0)
    (D src : ℕ→Expr L) (H P : L[X]) (hH : H.Monic) (d : ℕ) (hd : H.natDegree=d)
    (hD : ∀ k,(D k).eval lit=H.coeff k) (hP : ∀ k,(src k).eval lit=P.coeff k) (k : ℕ) :
    (actualDV D d (actualTake src (d+28)) 28 k).eval lit =
     ((actualCut P (d+28))%ₘ H).coeff k := by
  rw [actualDV_eval lit _ _ d 28 H (actualCut P (d+28)) hD
    (fun j=>actualTake_eval lit h0 _ P hP _ j),
    actualDVP_mod _ _ _ _ hH hd]
  exact actualCut_deg _ _

#print axioms GammaActualFixedOneReplay.actual_left_28

theorem actual_left_28_at_q (D src : ℕ→Expr L) (d k : ℕ)
    (q u0 i0 eu ei u i w : L)
    (hU0 : u0^3=2+q*eu) (hI0 : i0^2= -1+q*ei)
    (hu : u^3=2) (hi : i^2= -1) (hW : w^3=1) (hw : w≠1)
    (D0 P0 : L[X]) (hm0 : D0.Monic) (hd0 : D0.natDegree=d)
    (hD0 : ∀j,(D j).eval (fun x=>x.ev u0 i0 q)=D0.coeff j)
    (hP0 : ∀j,(src j).eval (fun x=>x.ev u0 i0 q)=P0.coeff j)
    (hZero : ∀ a b : L, (a=u ∨ a=u*w ∨ a=u*w^2) → (b=i ∨ b= -i) →
      ∃ Da Pa : L[X], Da.Monic ∧ Da.natDegree=d ∧
        (∀j,(D j).eval (fun x=>value a b x.c)=Da.coeff j) ∧
        (∀j,(src j).eval (fun x=>value a b x.c)=Pa.coeff j) ∧
        ((actualCut Pa (d+28))%ₘ Da).coeff k=0) :
    ((actualCut P0 (d+28))%ₘ D0).coeff k =
      q*((actualDV D d (actualTake src (d+28)) 28 k).replay u0 i0 q eu ei).e := by
  apply actual_same_remainder_q_pull D (actualTake src (d+28)) d 28 k q u0 i0 eu ei u i w hU0 hI0 hu hi hW hw D0 (actualCut P0 (d+28))
    hm0 hd0 (actualCut_deg _ _) hD0
  · intro j
    apply actualTake_eval _ _ _ _ hP0
    simp [Pair.ev,value]
  · intro a b ha hb
    obtain ⟨Da,Pa,hM,hD,hD',hP,hz⟩ := hZero a b ha hb
    refine ⟨Da,actualCut Pa (d+28),hM,hD,actualCut_deg _ _,hD',?_,hz⟩
    intro j
    apply actualTake_eval _ _ _ _ hP
    simp [value]

#print axioms GammaActualFixedOneReplay.actual_left_28_at_q
end GammaActualFixedOneReplay
