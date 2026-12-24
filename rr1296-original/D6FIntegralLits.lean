import D6FNorSame
import D6FixedStart
namespace GammaActualIntegralLiterals
open GammaActualKxLane GammaActualFixedNorExpr Polynomial
variable {L : Type*} [Field L] [CharZero L]

def kx (a b c d : L) : Expr L :=
  .lit ⟨fun k=>if k=0 then a else if k=1 then b else if k=2 then c else if k=3 then d else 0,0⟩
theorem kx_eval (a b c d u i q : L) :
    (kx a b c d).eval (fun x=>x.ev u i q)=a+b*u+c*u^2+d*i ∧
    (kx a b c d).eval (fun x=>value u i x.c)=a+b*u+c*u^2+d*i := by
  have H : value u i (fun k:Fin 6=>if k=0 then a else if k=1 then b else if k=2 then c else if k=3 then d else 0)
      =a+b*u+c*u^2+d*i := by
    unfold value mon
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    norm_num
    rw [show (2:Fin 5).succ=(3:Fin 6) from rfl,
        show (2:Fin 4).succ.succ=(4:Fin 6) from rfl,
        show (2:Fin 3).succ.succ.succ=(5:Fin 6) from rfl]
    simp
    ring
  constructor
  · simpa only [kx,Expr.eval,Pair.ev,mul_zero,add_zero] using H
  · simpa only [kx,Expr.eval] using H

def monoE (x : Expr L) (n : Nat) : PolyExpr L := fun k=>if k=n then x else zeroLit
theorem mono_eval (l : Pair L→L) (h0 : zeroLit.eval l=0)
    (x : Expr L) (z : L) (h : x.eval l=z) (n : Nat) :
    evalAgree l (monoE x n) (monomial n z) := by
  intro k
  rw [coeff_monomial]
  unfold monoE
  by_cases he : n=k
  · subst k; simp only [if_true,h]
  · rw [if_neg (Ne.symm he),if_neg he,h0]

def litTerm (a b c d : L) (n : Nat) : PolyExpr L := monoE (kx a b c d) n
def integralP : PolyExpr L := add (litTerm 128 0 0 0 6) (litTerm (-8192) 0 0 0 0)
def integralFour : PolyExpr L :=
  add (add (litTerm 1 0 0 0 6) (litTerm 0 0 0 16 3)) (litTerm (-64) 0 0 0 0)
def quartic (r : Bool) : PolyExpr L :=
  let s : L := if r then -1 else 1
  add (add (add (add (litTerm 1 0 0 0 4) (litTerm 0 (2*s) (2*s) 0 3))
      (litTerm 8 4 2 0 2)) (litTerm (8*s) (8*s) (4*s) 0 1)) (litTerm 0 0 8 0 0)

theorem evaluation_of_actual_literals
    (l : Pair L→L) (u i : L) (h0 : zeroLit.eval l=0)
    (hl : ∀ a b c d : L,(kx a b c d).eval l=a+b*u+c*u^2+d*i) :
    evalAgree l integralP (GammaFixedActualG2.sourceP : L[X]) ∧
    evalAgree l integralFour ((X:L[X])^6+C (16*i)*X^3-64) ∧
    ∀ r,evalAgree l (quartic r)
      (if r then GammaActualG7G8.reflectX (GammaActualG7G8.D (C u))
        else GammaActualG7G8.D (C u)) := by
  have H (a b c d : L) (n : Nat) : evalAgree l (litTerm a b c d n)
      (monomial n (a+b*u+c*u^2+d*i)) := mono_eval l h0 _ _ (hl a b c d) n
  have h (x y : PolyExpr L) (p q : L[X]) := actual_add l x y p q
  constructor
  · have hp := h _ _ _ _ (H 128 0 0 0 6) (H (-8192) 0 0 0 0)
    have hq : (monomial 6 (128+0*u+0*u^2+0*i) + monomial 0 (-8192+0*u+0*u^2+0*i):L[X])
        = GammaFixedActualG2.sourceP := by
      unfold GammaFixedActualG2.sourceP
      simp only [zero_mul,add_zero,monomial_zero_left,←C_mul_X_pow_eq_monomial,map_neg]
      ring
    rwa [←hq]
  constructor
  · have hp := h _ _ _ _ (h _ _ _ _ (H 1 0 0 0 6) (H 0 0 0 16 3)) (H (-64) 0 0 0 0)
    refine Eq.mp (congrArg (evalAgree l integralFour) ?_) hp
    simp only [zero_mul,add_zero,zero_add,monomial_zero_left,←C_mul_X_pow_eq_monomial,map_neg,map_one,map_ofNat]
    ring
  · intro r
    let k : L := if r then -1 else 1
    have hp := h _ _ _ _ (h _ _ _ _ (h _ _ _ _ (h _ _ _ _
        (H 1 0 0 0 4) (H 0 (2*k) (2*k) 0 3))
        (H 8 4 2 0 2)) (H (8*k) (8*k) (4*k) 0 1)) (H 0 0 8 0 0)
    apply Eq.mp (congrArg (evalAgree l (quartic r)) ?_) hp
    cases r <;>
      simp [k,GammaActualG7G8.D,GammaActualG7G8.reflectX, ←C_mul_X_pow_eq_monomial,
        add_comp,mul_comp,pow_comp,map_add,map_mul,map_pow,map_ofNat] <;> ring

theorem actual_four_only_exact (i q e : L) (hi : i^2= -1+q*e) :
    (GammaFixedSupportCoprime.g4 i)^2 =
      ((X:L[X])^6+C (16*i)*X^3-64)+C (64*q*e) := by
  have H := congrArg (C : L→+*L[X]) hi
  simp only [map_pow,map_add,map_neg,map_one,map_mul] at H
  unfold GammaFixedSupportCoprime.g4
  simp only [map_mul,map_ofNat]
  linear_combination 64*H

#print axioms GammaActualIntegralLiterals.evaluation_of_actual_literals
#print axioms GammaActualIntegralLiterals.actual_four_only_exact

def eOne : PolyExpr L := litTerm 1 0 0 0 0
noncomputable def pwr (a : PolyExpr L) : Nat→PolyExpr L
  | 0=>eOne
  | n+1=>mul (pwr a n) a
theorem pwr_eval (l : Pair L→L) (h0 : zeroLit.eval l=0)
    (h1 : (kx (1:L) 0 0 0).eval l=1) (a : PolyExpr L) (A : L[X]) (ha : evalAgree l a A) (n : Nat) :
    evalAgree l (pwr a n) (A^n) := by
  induction n with
  | zero =>
    simpa only [pwr,eOne,litTerm,pow_zero,monomial_zero_left,map_one] using mono_eval l h0 _ _ h1 0
  | succ n ih =>
    rw [pow_succ]
    exact actual_mul l h0 _ _ _ _ ih ha

def block3 : PolyExpr L := add (litTerm 1 0 0 0 6) (litTerm 64 0 0 0 0)
def block5 : PolyExpr L := add (litTerm 1 0 0 0 1) (litTerm 2 0 0 0 0)
def block6 : PolyExpr L := add (add (litTerm 1 0 0 0 2) (litTerm 2 0 0 0 1)) (litTerm 4 0 0 0 0)
def block9 : PolyExpr L := add (litTerm 1 0 0 0 1) (litTerm (-2) 0 0 0 0)

noncomputable def actualHexpr (k1 k3 k4 k5 k6 k7 k8 k9 : Nat) : PolyExpr L :=
  mul (mul (mul (mul (mul (mul (mul (pwr (litTerm 1 0 0 0 3) k1)
      (pwr block3 k3)) (pwr integralFour k4)) (pwr block5 k5))
      (pwr block6 k6)) (pwr (quartic false) k7)) (pwr (quartic true) k8)) (pwr block9 k9)

theorem actualHexpr_eval (l : Pair L→L) (u i : L) (h0 : zeroLit.eval l=0)
    (hl : ∀ a b c d : L,(kx a b c d).eval l=a+b*u+c*u^2+d*i)
    (k1 k3 k4 k5 k6 k7 k8 k9 : Nat) :
    evalAgree l (actualHexpr k1 k3 k4 k5 k6 k7 k8 k9)
      (((X:L[X])^3)^k1*GammaFixedSupportCoprime.midB^k3*
        ((X:L[X])^6+C (16*i)*X^3-64)^k4*GammaFixedSupportCoprime.g5^k5*
        GammaFixedSupportCoprime.g6^k6*(GammaActualG7G8.D (C u))^k7*
        (GammaActualG7G8.reflectX (GammaActualG7G8.D (C u)))^k8*GammaFixedSupportCoprime.g9^k9) := by
  have H (a : L) (n : Nat) : evalAgree l (litTerm a 0 0 0 n) (C a*X^n) := by
    rw [C_mul_X_pow_eq_monomial]
    apply mono_eval l h0
    simpa using hl a 0 0 0
  have h1 : (kx (1:L) 0 0 0).eval l=1 := by simpa using hl 1 0 0 0
  have h3 : evalAgree l block3 GammaFixedSupportCoprime.midB := by
    unfold block3 GammaFixedSupportCoprime.midB
    have t := actual_add l _ _ _ _ (H 1 6) (H 64 0)
    simpa only [map_one,one_mul,pow_zero,mul_one,map_ofNat] using t
  have h5 : evalAgree l block5 GammaFixedSupportCoprime.g5 := by
    unfold block5 GammaFixedSupportCoprime.g5
    have t := actual_add l _ _ _ _ (H 1 1) (H 2 0)
    simpa only [map_one,one_mul,pow_zero,pow_one,mul_one,map_ofNat] using t
  have h6 : evalAgree l block6 GammaFixedSupportCoprime.g6 := by
    unfold block6 GammaFixedSupportCoprime.g6
    have t := actual_add l _ _ _ _ (actual_add l _ _ _ _ (H 1 2) (H 2 1)) (H 4 0)
    simpa only [map_one,one_mul,pow_zero,pow_one,mul_one,map_ofNat] using t
  have h9 : evalAgree l block9 GammaFixedSupportCoprime.g9 := by
    unfold block9 GammaFixedSupportCoprime.g9
    have t := actual_add l _ _ _ _ (H 1 1) (H (-2) 0)
    simpa only [map_one,one_mul,pow_zero,pow_one,mul_one,map_neg,map_ofNat,sub_eq_add_neg] using t
  obtain ⟨_,h4,h78⟩ := evaluation_of_actual_literals l u i h0 hl
  have h7 : evalAgree l (quartic false) (GammaActualG7G8.D (C u)) := h78 false
  have h8 : evalAgree l (quartic true) (GammaActualG7G8.reflectX (GammaActualG7G8.D (C u))) := h78 true
  have hX : evalAgree l (litTerm 1 0 0 0 3) ((X:L[X])^3) := by simpa only [map_one,one_mul] using H 1 3
  unfold actualHexpr
  apply actual_mul l h0 _ _ _ _ _ (pwr_eval l h0 h1 _ _ h9 k9)
  apply actual_mul l h0 _ _ _ _ _ (pwr_eval l h0 h1 _ _ h8 k8)
  apply actual_mul l h0 _ _ _ _ _ (pwr_eval l h0 h1 _ _ h7 k7)
  apply actual_mul l h0 _ _ _ _ _ (pwr_eval l h0 h1 _ _ h6 k6)
  apply actual_mul l h0 _ _ _ _ _ (pwr_eval l h0 h1 _ _ h5 k5)
  apply actual_mul l h0 _ _ _ _ _ (pwr_eval l h0 h1 _ _ h4 k4)
  exact actual_mul l h0 _ _ _ _ (pwr_eval l h0 h1 _ _ hX k1) (pwr_eval l h0 h1 _ _ h3 k3)

theorem actualHexpr_exact_conjugate (l : Pair L→L) (u i : L) (hi : i^2= -1)
    (h0 : zeroLit.eval l=0) (hl : ∀ a b c d : L,(kx a b c d).eval l=a+b*u+c*u^2+d*i)
    (k1 k3 k4 k5 k6 k7 k8 k9 : Nat) :
    evalAgree l (actualHexpr k1 k3 k4 k5 k6 k7 k8 k9)
       (GammaActualFixedStartJoined.actualH u i k1 k3 k4 k5 k6 k7 k8 k9) := by
  have h : (GammaFixedSupportCoprime.g4 i)^2=((X:L[X])^6+C (16*i)*X^3-64) := by
    have h0 := actual_four_only_exact i 0 0 (by simpa using hi)
    simpa using h0
  unfold GammaActualFixedStartJoined.actualH
  rw [pow_mul (GammaFixedSupportCoprime.g4 i) 2 k4,h,
      GammaFixedSupportCoprime.Dr_actual]
  have hD : GammaFixedSupportCoprime.D (C u)=GammaActualG7G8.D (C u) := rfl
  rw [hD]
  rw [pow_mul (X:L[X]) 3 k1]
  exact actualHexpr_eval l u i h0 hl k1 k3 k4 k5 k6 k7 k8 k9
#print axioms GammaActualIntegralLiterals.actualHexpr_eval
#print axioms GammaActualIntegralLiterals.actualHexpr_exact_conjugate
end GammaActualIntegralLiterals
