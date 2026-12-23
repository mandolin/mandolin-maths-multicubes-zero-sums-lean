import Mathlib.Tactic.Ring
import D6SameRawLane
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import D6FixedG78



namespace GammaActualFixedNorExpr
open GammaActualKxLane Polynomial
variable {K : Type*} [CommRing K]
abbrev PolyExpr (K : Type*) [CommRing K] := ℕ→Expr K

def zeroLit : Expr K := .lit ⟨fun _=>0,0⟩
def t3Lit : Expr K := .lit ⟨fun k=>if k=0 then 3 else 0,0⟩
def sums : List (Expr K)→Expr K
  | [] => zeroLit
  | a::l => .plus a (sums l)
def add (a b : PolyExpr K) : PolyExpr K := fun k=>.plus (a k) (b k)
def sub (a b : PolyExpr K) : PolyExpr K := fun k=>.plus (a k) (.neg (b k))
noncomputable def mul (a b : PolyExpr K) : PolyExpr K :=
  fun k=>sums ((Finset.antidiagonal k).toList.map (fun ab=>.times (a ab.1) (b ab.2)))
def scale3 (a : PolyExpr K) : PolyExpr K := fun k=>.times t3Lit (a k)
noncomputable def cube (a : PolyExpr K) : PolyExpr K := mul a (mul a a)

noncomputable def actualNor (P A B C : PolyExpr K) : PolyExpr K :=
  sub (add (cube A) (mul P (add (cube B) (mul P (cube C)))))
    (scale3 (mul (mul A B) (mul C P)))

def evalAgree (l : Pair K → K) (p : PolyExpr K) (q : K[X]) : Prop :=
  ∀k,(p k).eval l=q.coeff k

theorem sums_eval (l : Pair K→K) (h0 : zeroLit.eval l=0) (L : List (Expr K)) :
    (sums L).eval l=(L.map (fun x=>x.eval l)).sum := by
  induction L with
  | nil => exact h0
  | cons a b ih => simp [sums,Expr.eval,ih]

theorem actual_add (l : Pair K→K) (a b : PolyExpr K) (A B : K[X])
    (ha : evalAgree l a A) (hb : evalAgree l b B) : evalAgree l (add a b) (A+B) := by
  intro k
  simp [add,Expr.eval,ha k,hb k]

theorem actual_sub (l : Pair K→K) (a b : PolyExpr K) (A B : K[X])
    (ha : evalAgree l a A) (hb : evalAgree l b B) : evalAgree l (sub a b) (A-B) := by
  intro k
  simp [sub,Expr.eval,ha k,hb k,sub_eq_add_neg]

theorem actual_mul (l : Pair K→K) (h0 : zeroLit.eval l=0) (a b : PolyExpr K) (A B : K[X])
    (ha : evalAgree l a A) (hb : evalAgree l b B) : evalAgree l (mul a b) (A*B) := by
  intro k
  rw [Polynomial.coeff_mul]
  unfold mul
  rw [sums_eval _ h0,List.map_map,Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro j _
  exact (show (a j.1).eval l*(b j.2).eval l=A.coeff j.1*B.coeff j.2 by rw [ha,hb])

theorem actual_cube (l : Pair K→K) (h0 : zeroLit.eval l=0) (a : PolyExpr K) (A : K[X])
    (ha : evalAgree l a A) : evalAgree l (cube a) (A^3) := by
  rw [show A^3=A*(A*A) by rw [pow_succ,pow_succ,pow_one]; ac_rfl]
  exact actual_mul l h0 _ _ _ _ ha (actual_mul l h0 _ _ _ _ ha ha)

theorem actual_scale3 (l : Pair K→K) (h3 : t3Lit.eval l=3) (a : PolyExpr K) (A : K[X])
    (ha : evalAgree l a A) : evalAgree l (scale3 a) (Polynomial.C 3*A) := by
  intro k
  simp [scale3,Expr.eval,Polynomial.coeff_C_mul,h3,ha k]

theorem actual_nor_eval (l : Pair K→K) (h0 : zeroLit.eval l=0) (h3 : t3Lit.eval l=3)
    (P A B C : PolyExpr K) (P0 A0 B0 C0 : K[X])
    (hP : evalAgree l P P0) (hA : evalAgree l A A0) (hB : evalAgree l B B0) (hC : evalAgree l C C0) :
    evalAgree l (actualNor P A B C)
      (A0^3+P0*(B0^3+P0*C0^3)-Polynomial.C 3*((A0*B0)*(C0*P0))) := by
  apply actual_sub
  · apply actual_add
    · exact actual_cube l h0 _ _ hA
    · apply actual_mul l h0 _ _ _ _ hP
      apply actual_add
      · exact actual_cube l h0 _ _ hB
      · exact actual_mul l h0 _ _ _ _ hP (actual_cube l h0 _ _ hC)
  · apply actual_scale3 l h3
    exact actual_mul l h0 _ _ _ _
      (actual_mul l h0 _ _ _ _ hA hB) (actual_mul l h0 _ _ _ _ hC hP)

#print axioms GammaActualFixedNorExpr.actual_nor_eval
end GammaActualFixedNorExpr



namespace GammaActualFixedBasis
open Matrix GammaActualKxLane
variable {K i j r t : Type*} [CommRing K] [Fintype i] [Fintype j]
abbrev Six (K : Type*) := Fin 6→K

def fixedCoeffs (B : Matrix i j (Six K)) (a : j→K) (row : i) (k : Fin 6) : K :=
    ∑c, B row c k*a c

def fixedEval (u v : K) (B : Matrix i j (Six K)) : Matrix i j K :=
    fun x y=>value u v (B x y)

def fixedStart (u v : K) (B : Matrix i j (Six K)) (a : j→K) : i→K :=
    fun row=>value u v (fixedCoeffs B a row)

def project (V : Matrix t i K) (u v : K) (B : Matrix i j (Six K)) :
    Matrix t j K := fun rr cc=>∑k, V rr k*value u v (B k cc)

theorem actual_Fixed_eval_eq_start (u v : K) (B : Matrix i j (Six K)) (a : j→K) :
    fixedStart u v B a=fixedEval u v B*ᵥa := by
  ext x
  simp only [fixedStart,fixedCoeffs,fixedEval,Matrix.mulVec,dotProduct,value,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actual_project_start (V : Matrix t i K) (u v : K)
    (B : Matrix i j (Six K)) (a : j→K) :
    V*ᵥfixedStart u v B a=project V u v B*ᵥa := by
  rw [actual_Fixed_eval_eq_start,Matrix.mulVec_mulVec]
  rfl

theorem actual_old_kernel_and_active_bridge (O : Matrix r i K) (V : Matrix t i K)
    (u v : K) (B : Matrix i j (Six K)) (a : j→K) (q : K)
    (hO : O*fixedEval u v B=0) (w : t→K)
    (hV : project V u v B*ᵥa=q•w) :
    O*ᵥfixedStart u v B a=0 ∧ V*ᵥfixedStart u v B a=q•w := by
  constructor
  · rw [actual_Fixed_eval_eq_start,Matrix.mulVec_mulVec,hO,Matrix.zero_mulVec]
  · rw [actual_project_start,hV]

#print axioms GammaActualFixedBasis.actual_old_kernel_and_active_bridge

theorem actual_kernel_binds_each_conjugate (u v : K) (hu : u^3=2) (hv : v^2= -1)
    (A : Matrix r i (Six K)) (B : Matrix i j (Six K))
    (hAB : ∀ o c k, (∑x, rawMul (A o x) (B x c) k)=0) :
    fixedEval u v A*fixedEval u v B=0 := by
  classical
  ext o c
  have hh : value u v (fun k=>∑x, rawMul (A o x) (B x c) k)=0 := by simp [hAB,value]
  have hmap :
      value u v (fun k=>∑x, rawMul (A o x) (B x c) k)=
      ∑x,value u v (rawMul (A o x) (B x c)) := by
    unfold value
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hmap] at hh
  simp only [actual_raw_low_embedding u v hu hv] at hh
  exact hh

#print axioms GammaActualFixedBasis.actual_kernel_binds_each_conjugate

def fixedStartExpr (B : Matrix i j (Six K)) (a : j→K) (row : i) : Expr K :=
  .lit ⟨fixedCoeffs B a row,0⟩

theorem actual_one_expr_for_old_generated_coordinates (B : Matrix i j (Six K)) (a : j→K)
    (u i0 q : K) (row : i) :
   (fixedStartExpr B a row).eval (fun x=>x.ev u i0 q)=fixedStart u i0 B a row ∧
   (fixedStartExpr B a row).eval (fun x=>value u i0 x.c)=fixedStart u i0 B a row := by
  simp [fixedStartExpr, fixedStart, Expr.eval,Pair.ev]

#print axioms GammaActualFixedBasis.actual_one_expr_for_old_generated_coordinates
end GammaActualFixedBasis

namespace GammaActualFixedCorporate
open GammaActualKxLane GammaActualFixedNorExpr GammaActualFixedBasis GammaIntegralJetRows Polynomial Matrix
variable {K i j : Type*} [CommRing K] [Fintype i] [Fintype j]

noncomputable def actualPackExpr (ab : i→ℕ×ℕ) (src : i→Expr K) (b : ℕ) : PolyExpr K :=
    fun k => sums ((Finset.univ : Finset i).toList.map (fun x=>
      if (ab x).2=b ∧ (ab x).1=k then src x else zeroLit))

theorem actual_pack_same (l : Pair K→K) (h0 : zeroLit.eval l=0)
    (ab : i→ℕ×ℕ) (src : i→Expr K) (f : i→K)
    (hf : ∀x,(src x).eval l=f x) (b : ℕ) :
    evalAgree l (actualPackExpr ab src b) (pack ab f b) := by
  intro k
  unfold actualPackExpr pack
  rw [sums_eval _ h0,List.map_map,Finset.sum_map_toList,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro t _
  change (if (ab t).2=b ∧ (ab t).1=k then src t else zeroLit).eval l =
    (if (ab t).2=b then C (f t)*X^(ab t).1 else 0).coeff k
  by_cases h : (ab t).2=b
  · by_cases m : (ab t).1=k
    · subst k
      rw [if_pos ⟨h,rfl⟩,if_pos h,hf,coeff_C_mul_X_pow,if_pos rfl]
    · have m' : k≠(ab t).1 := Ne.symm m
      rw [if_neg (fun hm=>m hm.2),if_pos h,h0,coeff_C_mul_X_pow,if_neg m']
  · simp only [h,if_false,false_and,h0,coeff_zero]

theorem all_lit (u v q : K) : zeroLit.eval (fun x=>x.ev u v q)=0 ∧
    t3Lit.eval (fun x=>x.ev u v q)=3 ∧
    zeroLit.eval (fun x=>value u v x.c)=0 ∧ t3Lit.eval (fun x=>value u v x.c)=3 := by
  simp [zeroLit,t3Lit,Expr.eval,Pair.ev,value,Finset.sum_ite_eq,Finset.sum_ite_eq',mon]

theorem actual_same_nor_from_fixed (ab : i→ℕ×ℕ) (B : Matrix i j (Six K)) (a : j→K)
    (P : PolyExpr K) (PP : K[X]) (u v q : K) :
    let c := fixedStart u v B a
    let s := fixedStartExpr B a
    let N := actualNor P (actualPackExpr ab s 0) (actualPackExpr ab s 1) (actualPackExpr ab s 2)
    let Cp := pack ab c 2
    let Bp := pack ab c 1
    let Ap := pack ab c 0
    (evalAgree (fun t=>t.ev u v q) P PP →
      evalAgree (fun t=>t.ev u v q) N (Ap^3+PP*(Bp^3+PP*Cp^3)-C 3*((Ap*Bp)*(Cp*PP)))) ∧
    (evalAgree (fun t=>value u v t.c) P PP →
      evalAgree (fun t=>value u v t.c) N (Ap^3+PP*(Bp^3+PP*Cp^3)-C 3*((Ap*Bp)*(Cp*PP)))) := by
  dsimp only
  obtain ⟨h0,h3,h0',h3'⟩ := all_lit u v q
  have H x := actual_one_expr_for_old_generated_coordinates B a u v q x
  constructor
  · intro hp
    apply actual_nor_eval _ h0 h3 _ _ _ _ _ _ _ _ hp
    all_goals apply actual_pack_same _ h0 _ _ _ (fun k=>(H k).1)
  · intro hp
    apply actual_nor_eval _ h0' h3' _ _ _ _ _ _ _ _ hp
    all_goals apply actual_pack_same _ h0' _ _ _ (fun k=>(H k).2)

#print axioms GammaActualFixedCorporate.actual_same_nor_from_fixed
end GammaActualFixedCorporate
