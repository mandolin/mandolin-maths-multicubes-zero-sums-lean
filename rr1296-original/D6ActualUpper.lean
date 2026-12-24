import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
set_option maxRecDepth 1024
set_option maxHeartbeats 350000
namespace Triple61Mathlib
open Polynomial Matrix
variable {K : Type*} [CommRing K] [Nontrivial K] {n : Type*} [Fintype n] [DecidableEq n]
noncomputable def adjPoly (M : Matrix n n K) : Polynomial (Matrix n n K) :=
  matPolyEquiv (Matrix.charmatrix M).adjugate
theorem adjPoly_recur (M : Matrix n n K) (k : Nat) :
    (adjPoly M).coeff k = M.charpoly.coeff (k+1) • (1 : Matrix n n K) +
       (adjPoly M).coeff (k+1) * M := by
  have H : M.charpoly • (1 : Matrix n n K[X]) =
      (Matrix.charmatrix M).adjugate * Matrix.charmatrix M :=
    (Matrix.adjugate_mul _).symm
  apply_fun matPolyEquiv at H
  rw [map_mul,Matrix.matPolyEquiv_charmatrix,matPolyEquiv_smul_one] at H
  have E := congrArg (fun p : Polynomial (Matrix n n K) => p.coeff (k+1)) H
  change (M.charpoly.map (algebraMap K (Matrix n n K))).coeff (k+1) =
    (adjPoly M * (X - C M)).coeff (k+1) at E
  rw [Polynomial.coeff_map,mul_sub,Polynomial.coeff_sub,Polynomial.coeff_mul_X,Polynomial.coeff_mul_C] at E
  have F := congrArg (fun v : Matrix n n K => v+(adjPoly M).coeff (k+1)*M) E
  simpa [sub_add_cancel,Algebra.algebraMap_eq_smul_one] using F.symm
theorem adjPoly_above (M : Matrix n n K) :
    (adjPoly M).coeff (Fintype.card n)=0 := by
  by_contra h
  have hd := Polynomial.le_natDegree_of_ne_zero h
  have h1 : (adjPoly M).coeff ((adjPoly M).natDegree+1)=0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 : M.charpoly.coeff ((adjPoly M).natDegree+1)=0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [Matrix.charpoly_natDegree_eq_dim]
    omega
  have E := adjPoly_recur M (adjPoly M).natDegree
  rw [h1,h2,zero_smul,zero_mul,add_zero,Polynomial.coeff_natDegree,
      Polynomial.leadingCoeff_eq_zero] at E
  exact h (by rw [E]; simp)
noncomputable def adjHorner (M : Matrix n n K) (k : Nat) : Nat → Matrix n n K
  | 0 => 0
  | l+1 => M.charpoly.coeff (k+1) • (1 : Matrix n n K) + adjHorner M (k+1) l * M
theorem adjPoly_horner (M : Matrix n n K) (k l : Nat)
    (H : (adjPoly M).coeff (k+l)=0) : (adjPoly M).coeff k=adjHorner M k l := by
  induction l generalizing k with
  | zero => simpa [adjHorner] using H
  | succ l ih =>
    rw [adjHorner,adjPoly_recur M k,ih (k+1)]
    have e : k+1+l=k+(l+1) := by omega
    exact e ▸ H
theorem adjPoly_zero_horner (M : Matrix n n K) :
  (adjPoly M).coeff 0=adjHorner M 0 (Fintype.card n) :=
    adjPoly_horner M 0 _ (by simpa using adjPoly_above M)

open scoped BigOperators
theorem adjHorner_sum (M : Matrix n n K) (k l : Nat) :
    adjHorner M k l = ∑ i ∈ Finset.range l, M.charpoly.coeff (k+i+1) • M^i := by
  induction l generalizing k with
  | zero => simp [adjHorner]
  | succ l ih =>
    rw [adjHorner,ih,Finset.sum_range_succ',Finset.sum_mul]
    simp only [Matrix.smul_mul,pow_zero,Nat.add_zero,one_mul]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    congr 2
    omega
theorem adjPoly_zero_is_adj_neg (M : Matrix n n K) :
    (adjPoly M).coeff 0=(-M).adjugate := by
  let e := Polynomial.evalRingHom (0 : K)
  have E : e.mapMatrix (Matrix.charmatrix M)= -M := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [e,Matrix.charmatrix_apply_eq]
    · simp [e,Matrix.charmatrix_apply_ne _ _ _ hij]
  have H := e.map_adjugate (Matrix.charmatrix M)
  rw [E] at H
  rw [←H]
  ext i j
  rw [adjPoly,matPolyEquiv_coeff_apply,Polynomial.coeff_zero_eq_eval_zero]
  rfl

theorem adjugate_sum_even (M : Matrix n n K)
    (sg : (-1 : K)^(Fintype.card n-1) = -1) :
    M.adjugate = -(∑ i ∈ Finset.range (Fintype.card n), M.charpoly.coeff (i+1) • M^i) := by
  have H := adjPoly_zero_horner M
  rw [adjPoly_zero_is_adj_neg,adjHorner_sum] at H
  have E := Matrix.adjugate_smul (-1 : K) M
  rw [neg_one_smul, sg, neg_one_smul] at E
  rw [E] at H
  simp only [Nat.zero_add] at H
  exact neg_eq_iff_eq_neg.mp H
theorem adjugate24_sum (M : Matrix (Fin 24) (Fin 24) K) :
    M.adjugate = -(∑ i ∈ Finset.range 24, M.charpoly.coeff (i+1) • M^i) := by
  have h : Fintype.card (Fin 24)=24 := Fintype.card_fin 24
  have sig : (-1 : K)^(Fintype.card (Fin 24)-1) = -1 := by rw [h]; norm_num
  have E := adjugate_sum_even M sig
  rw [h] at E
  exact E
theorem rho_adj24 (M : Matrix (Fin 24) (Fin 24) K) (w x : Fin 24 → K) :
    (w ᵥ* M.adjugate) ⬝ᵥ x =
      -(∑ i ∈ Finset.range 24, M.charpoly.coeff (i+1) • ((w ᵥ* M^i) ⬝ᵥ x)) := by
  simp only [adjugate24_sum,Matrix.vecMul_neg,neg_dotProduct,Matrix.vecMul_sum,
    sum_dotProduct,Matrix.vecMul_smul,smul_dotProduct]
#print axioms rho_adj24
#print axioms adjPoly_zero_horner
#print axioms adjugate24_sum

end Triple61Mathlib

namespace Triple61Mathlib
open Polynomial
theorem border2_regular {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (B : Matrix n (Fin 2) K) (C : Matrix (Fin 2) n K)
    (ha : IsLeftRegular A.det) :
    A.det * (Matrix.fromBlocks A B C (0 : Matrix (Fin 2) (Fin 2) K)).det =
      (C * A.adjugate * B).det := by
  let F := Matrix.fromBlocks A B C (0 : Matrix (Fin 2) (Fin 2) K)
  let G := Matrix.fromBlocks (1 : Matrix n n K) (-(A.adjugate*B)) (0 : Matrix (Fin 2) n K)
    (A.det • (1 : Matrix (Fin 2) (Fin 2) K))
  have E : F*G=Matrix.fromBlocks A (0 : Matrix n (Fin 2) K) C (-(C*A.adjugate*B)) := by
    simp [F,G,Matrix.fromBlocks_multiply,← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.mul_smul]
  have D := congrArg Matrix.det E
  change (F*G).det = _ at D
  rw [Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂,Matrix.det_neg] at D
  have hG : G.det=A.det^2 := by simp [G,Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul]
  rw [hG] at D
  norm_num at D
  apply ha
  change A.det * (A.det * F.det)=A.det * ((C*A.adjugate*B).det)
  convert D using 1 <;> ring
theorem border2_all {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (B : Matrix n (Fin 2) K) (C₀ : Matrix (Fin 2) n K) :
    A.det * (Matrix.fromBlocks A B C₀ (0 : Matrix (Fin 2) (Fin 2) K)).det =
      (C₀ * A.adjugate * B).det := by
  let g := A.map Polynomial.C + (Polynomial.X : K[X]) • (1 : Matrix n n K[X])
  let e := Polynomial.evalRingHom (0 : K)
  have ha : IsRegular g.det := by
    refine Polynomial.Monic.isRegular ?_
    simp only [g, Polynomial.Monic.def, ← Polynomial.leadingCoeff_det_X_one_add_C A, add_comm]
  have H := congrArg e (border2_regular g (B.map Polynomial.C) (C₀.map Polynomial.C) ha.left)
  have hg : e.mapMatrix g=A := by ext i j; simp [e,g]
  have hb : (B.map Polynomial.C).map e=B := by ext i j; simp [e]
  have hc : (C₀.map Polynomial.C).map e=C₀ := by ext i j; simp [e]
  have hF : e.mapMatrix (Matrix.fromBlocks g (B.map Polynomial.C) (C₀.map Polynomial.C)
      (0 : Matrix (Fin 2) (Fin 2) K[X]))=Matrix.fromBlocks A B C₀ 0 := by
    ext i j
    cases i <;> cases j <;> simp_all [e,g]
  rw [map_mul,RingHom.map_det,RingHom.map_det,RingHom.map_det,hF,hg] at H
  change A.det * (Matrix.fromBlocks A B C₀ 0).det =
    (((C₀.map Polynomial.C) * g.adjugate * (B.map Polynomial.C)).map e).det at H
  rw [Matrix.map_mul,Matrix.map_mul,hc,hb] at H
  have hadj : g.adjugate.map e = A.adjugate := by
    change e.mapMatrix g.adjugate=A.adjugate
    rw [RingHom.map_adjugate,hg]
  rwa [hadj] at H

theorem border2_cross {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (B : Matrix n (Fin 2) K) (C : Matrix (Fin 2) n K)
    (r u v h : K)
    (Hu : (C*A.adjugate*B) 0 0=u)
    (Hr : (C*A.adjugate*B) 0 1=r)
    (Hh : (C*A.adjugate*B) 1 0=h)
    (Hv : (C*A.adjugate*B) 1 1=v) :
    u*v-r*h = A.det * (Matrix.fromBlocks A B C (0 : Matrix (Fin 2) (Fin 2) K)).det := by
  rw [border2_all,Matrix.det_fin_two,Hu,Hr,Hh,Hv]
#print axioms border2_all
#print axioms border2_cross
end Triple61Mathlib
namespace GammaActualDetJac35
open Matrix
noncomputable section
variable {K : Type*} [CommRing K]

variable {I : Type*} [Fintype I] [DecidableEq I]
def crows (phi psi : I→K) : Matrix (Fin 2) I K :=
  fun i j => if i=0 then phi j else psi j
def bcols (x e : I→K) : Matrix I (Fin 2) K :=
  fun i j => if j=0 then x i else e i
def actualDetJac (A : Matrix I I K) (x e phi phiy : I→K) :=
  (Matrix.fromBlocks A (bcols x e) (crows phi phiy) (0 : Matrix (Fin 2) (Fin 2) K)).det

theorem row_col_same (A : Matrix I I K) (x e phi psi : I→K) (i j : Fin 2) :
    (crows phi psi * A.adjugate * bcols x e) i j =
      ((if i=0 then phi else psi) ᵥ* A.adjugate) ⬝ᵥ (if j=0 then x else e) := by
  fin_cases i <;> fin_cases j <;> simp [crows, bcols,Matrix.mul_apply,Matrix.vecMul,dotProduct]

theorem actual_detjac (A V : Matrix I I K) (phi x e : I→K)
    (hc : V * A.adjugate=A.adjugate * V) :
    let v := phi ᵥ* A.adjugate
    A.det * actualDetJac A x e phi (phi ᵥ* V) =
      (v ⬝ᵥ x) * (v ⬝ᵥ V *ᵥ e) - (v ⬝ᵥ e) * (v ⬝ᵥ V *ᵥ x) := by
  dsimp only
  have hv : (phi ᵥ* V) ᵥ* A.adjugate = (phi ᵥ* A.adjugate) ᵥ* V := by
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,hc]
  rw [actualDetJac,Triple61Mathlib.border2_all,Matrix.det_fin_two,
    row_col_same,row_col_same,row_col_same,row_col_same]
  simp [hv,Matrix.dotProduct_mulVec]
#print axioms GammaActualDetJac35.actual_detjac
end
end GammaActualDetJac35


open Polynomial Matrix
namespace GammaActualQuotientMul
noncomputable section
variable {K : Type*} [CommRing K]
variable (f : K[X]) (hf : f.Monic)

def lm (z : AdjoinRoot f) : AdjoinRoot f →ₗ[K] AdjoinRoot f :=
  { toFun := fun w => z*w
    map_add' := by intro a b; exact mul_add _ _ _
    map_smul' := by intro c a; exact mul_smul_comm c z a }

def matQ : AdjoinRoot f →+* Matrix (Fin f.natDegree) (Fin f.natDegree) K where
  toFun z := LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.powerBasisAux' hf) (lm f z)
  map_zero' := by
    have h : lm f 0 = 0 := by ext a; simp [lm]
    rw [h,map_zero]
  map_one' := by
    have h : lm f 1 = 1 := by ext a; simp [lm]
    rw [h,LinearMap.toMatrix_one]
  map_add' := by
    intro x y
    have h : lm f (x+y) = lm f x + lm f y := by ext a; simp [lm,add_mul]
    rw [h,map_add]
  map_mul' := by
    intro x y
    have h : lm f (x*y) = lm f x * lm f y := by ext a; simp [lm,mul_assoc]
    rw [h,LinearMap.toMatrix_mul]

theorem matrix_actual_rem_column (g : K[X]) (i j : Fin f.natDegree) :
    matQ f hf (AdjoinRoot.mk f g) i j =
      ((g*X^j.val) %ₘ f).coeff i.val := by
  have hj := (AdjoinRoot.powerBasis' hf).basis_eq_pow j
  change (AdjoinRoot.powerBasisAux' hf) j = (AdjoinRoot.root f)^j.val at hj
  change LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.powerBasisAux' hf)
    (lm f (AdjoinRoot.mk f g)) i j = _
  rw [LinearMap.toMatrix_apply, hj]
  change (AdjoinRoot.powerBasisAux' hf).repr (AdjoinRoot.mk f g * (AdjoinRoot.root f)^j.val) i = _
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul,
      AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.modByMonicHom_mk]

theorem matrices_commute (a b : AdjoinRoot f) :
    matQ f hf a * matQ f hf b=matQ f hf b * matQ f hf a := by
  rw [← map_mul, ← map_mul,mul_comm a b]

theorem unitcolumn_is_product (a b : AdjoinRoot f) :
    matQ f hf a *ᵥ ((AdjoinRoot.powerBasisAux' hf).repr b : Fin f.natDegree→K) =
      ((AdjoinRoot.powerBasisAux' hf).repr (a*b) : Fin f.natDegree→K) := by
  rw [show matQ f hf a = LinearMap.toMatrix
    (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.powerBasisAux' hf) (lm f a) from rfl,
    LinearMap.toMatrix_mulVec_repr]
  rfl

theorem source_columns_power (g : K[X]) (n : ℕ) (i j : Fin f.natDegree) :
    (matQ f hf (AdjoinRoot.mk f g)^n) i j =
      (((g^n)*X^j.val) %ₘ f).coeff i.val := by
  rw [← map_pow,← map_pow,matrix_actual_rem_column]

#print axioms GammaActualQuotientMul.matrix_actual_rem_column
#print axioms GammaActualQuotientMul.matrices_commute
#print axioms GammaActualQuotientMul.unitcolumn_is_product
#print axioms GammaActualQuotientMul.source_columns_power
end
end GammaActualQuotientMul


namespace GammaQuotientAdjCommute
open Matrix Triple61Mathlib
variable {K : Type*} [CommRing K] [Nontrivial K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem commute_with_horner (A V : Matrix ι ι K) (h : V*A=A*V) (k l : ℕ) :
    V*adjHorner A k l=adjHorner A k l*V := by
  induction l generalizing k with
  | zero => simp [adjHorner]
  | succ l ih =>
    rw [adjHorner,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,
      ← mul_assoc,ih (k+1),mul_assoc,h,←mul_assoc]

theorem commute_with_adjugate (A V : Matrix ι ι K) (h : V*A=A*V) :
    V*A.adjugate=A.adjugate*V := by
  have hN : V*(-A)=(-A)*V := by simpa [mul_neg,neg_mul] using congrArg Neg.neg h
  have hh := commute_with_horner (-A) V hN 0 (Fintype.card ι)
  have hr := adjPoly_zero_horner (-A)
  rw [←hr,adjPoly_zero_is_adj_neg,neg_neg] at hh
  exact hh
#print axioms GammaQuotientAdjCommute.commute_with_adjugate
end GammaQuotientAdjCommute


open Polynomial
namespace GammaActualUpperPE
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
def Pe (e : R) : R[X] :=
    C (e^5)*X + C (45*e^4)*X^2 + C (1080*e^3)*X^3 +
    C (14580*e^2)*X^4 + C (104976*e)*X^5 + C 314928 * X^6
theorem actual_Pe (e : R) :
    (C e + C 18 * X)^6 - C (e^6) = C 108*Pe e := by
  simp only [Pe,map_pow,map_mul,map_ofNat]
  ring
theorem actual_Pe_quotient (ev : R[X] →+* S) (e : R) (g : R[X])
    (hs : e^6=1) (hg : ev (g^3-Pe e)=0) :
    (ev (C e+C 18*X))^6 = 1+ev (C 108)*(ev g)^3 := by
  have hh := congrArg ev (actual_Pe e)
  simp only [map_sub,map_mul,map_pow,hs,map_one,Polynomial.C_1] at hh
  have hp : ev (Pe e)=(ev g)^3 := by
    simp only [map_sub,map_pow] at hg
    exact (sub_eq_zero.mp hg).symm
  rw [hp] at hh
  linear_combination hh

theorem actual_ZNSH (n B H S W K3 K6 G : R)
    (h3 : W^3-H^2*G=(B*n)*K3)
    (h6 : S^6-H^5*(H+108*G)=(B*n)*K6) :
    4*(3*H*W)^3-S^6+H^6 = n*((108*H^3*K3-K6)*B) := by
  linear_combination (108*H^3)*h3-h6
#print axioms GammaActualUpperPE.actual_Pe_quotient
#print axioms GammaActualUpperPE.actual_ZNSH
end
end GammaActualUpperPE


namespace GammaUpperProductionCore
open Polynomial Matrix GammaActualQuotientMul GammaActualDetJac35 GammaQuotientAdjCommute
noncomputable section
variable {K : Type*} [CommRing K] [Nontrivial K]
variable (f : K[X]) (hf : f.Monic)
abbrev J (f : K[X]) := Fin f.natDegree

def alphaMatrix (alpha : AdjoinRoot f) := matQ f hf alpha

def obs (alpha : AdjoinRoot f) (phi : J f→K) (x : AdjoinRoot f) : K :=
  (phi ᵥ* (alphaMatrix f hf alpha).adjugate) ⬝ᵥ
    ((AdjoinRoot.powerBasisAux' hf).repr x : J f→K)

def jacActual (alpha : AdjoinRoot f) (phi : J f→K) (a x : AdjoinRoot f) : K :=
  actualDetJac (alphaMatrix f hf alpha) ((AdjoinRoot.powerBasisAux' hf).repr x)
    ((AdjoinRoot.powerBasisAux' hf).repr 1) phi (phi ᵥ* matQ f hf a)

theorem jac_actual_multiplication_normal
    (alpha : AdjoinRoot f) (phi : J f→K) (a x : AdjoinRoot f) :
    (alphaMatrix f hf alpha).det * jacActual f hf alpha phi a x =
      obs f hf alpha phi x * obs f hf alpha phi a -
      obs f hf alpha phi 1 * obs f hf alpha phi (a*x) := by
  have h := actual_detjac (alphaMatrix f hf alpha) (matQ f hf a) phi
    ((AdjoinRoot.powerBasisAux' hf).repr x) ((AdjoinRoot.powerBasisAux' hf).repr 1)
    (commute_with_adjugate _ _ (matrices_commute f hf a alpha))
  rw [unitcolumn_is_product, unitcolumn_is_product, mul_one] at h
  exact h

def powerdiff (alpha : AdjoinRoot f) (phi : J f→K) (a : AdjoinRoot f) : ℕ→K
  | 0 => 0
  | n+1 => obs f hf alpha phi a * powerdiff alpha phi a n +
      (obs f hf alpha phi 1)^n * jacActual f hf alpha phi a (a^(n+1))

theorem actual_powerdiff_quotient (alpha : AdjoinRoot f) (phi : J f→K)
    (a : AdjoinRoot f) (n : ℕ) :
    (alphaMatrix f hf alpha).det * powerdiff f hf alpha phi a n =
      (obs f hf alpha phi a)^(n+1)-(obs f hf alpha phi 1)^n*obs f hf alpha phi (a^(n+1)) := by
  induction n with
  | zero => simp [powerdiff]
  | succ n ih =>
    simp only [powerdiff,mul_add]
    rw [show (alphaMatrix f hf alpha).det * (obs f hf alpha phi a * powerdiff f hf alpha phi a n) =
        obs f hf alpha phi a * ((alphaMatrix f hf alpha).det * powerdiff f hf alpha phi a n) by ring,
      show (alphaMatrix f hf alpha).det * ((obs f hf alpha phi 1)^n *
          jacActual f hf alpha phi a (a^(n+1))) =
        (obs f hf alpha phi 1)^n * ((alphaMatrix f hf alpha).det *
          jacActual f hf alpha phi a (a^(n+1))) by ring,
      ih,jac_actual_multiplication_normal]
    rw [show a*a^(n+1)=a^(n+1+1) from (pow_succ' a (n+1)).symm]
    rw [pow_succ (obs f hf alpha phi a) (n+1),pow_succ (obs f hf alpha phi 1) n]
    ring

theorem obs_add (alpha : AdjoinRoot f) (phi : J f→K) (a b : AdjoinRoot f) :
    obs f hf alpha phi (a+b)=obs f hf alpha phi a+obs f hf alpha phi b := by
  simp [obs,dotProduct_add]
theorem obs_smul (alpha : AdjoinRoot f) (phi : J f→K) (c : K) (a : AdjoinRoot f) :
    obs f hf alpha phi (c•a)=c*obs f hf alpha phi a := by
  simp [obs, dotProduct_smul,smul_eq_mul]

theorem actual_source_ZNSH (g : K[X]) (eps : K) (hs : eps^6=1)
    (hfEq : f=g^3-GammaActualUpperPE.Pe eps) (alpha : AdjoinRoot f)
    (phi : J f→K) (B n : K) (hdet : (alphaMatrix f hf alpha).det=B*n) :
    let x := AdjoinRoot.mk f (C eps + C 18*X)
    let G := AdjoinRoot.mk f g
    let H := obs f hf alpha phi 1
    let S := obs f hf alpha phi x
    let W := obs f hf alpha phi G
    let K3 := powerdiff f hf alpha phi G 2
    let K6 := powerdiff f hf alpha phi x 5
    4*(3*H*W)^3-S^6+H^6=n*((108*H^3*K3-K6)*B) := by
  dsimp only
  let x := AdjoinRoot.mk f (C eps+C 18*X)
  let G := AdjoinRoot.mk f g
  have hz : AdjoinRoot.mk f (g^3-GammaActualUpperPE.Pe eps)=0 := by
    rw [←hfEq,AdjoinRoot.mk_self]
  have hrel := GammaActualUpperPE.actual_Pe_quotient (AdjoinRoot.mk f) eps g hs hz
  have hx : x^6=1+(108:K)•G^3 := by
    rw [Algebra.smul_def]
    simpa [x,G,AdjoinRoot.mk_C] using hrel
  have w3 := actual_powerdiff_quotient f hf alpha phi G 2
  have w6 := actual_powerdiff_quotient f hf alpha phi x 5
  rw [hdet] at w3 w6
  have hw6 : obs f hf alpha phi (x^6) =
      obs f hf alpha phi 1+108*obs f hf alpha phi (G^3) := by
    rw [hx,obs_add,obs_smul]
  change _ = (obs f hf alpha phi x)^6 -
      (obs f hf alpha phi 1)^5*obs f hf alpha phi (x^6) at w6
  rw [hw6] at w6
  exact GammaActualUpperPE.actual_ZNSH _ _ _ _ _ _ _ _ w3.symm w6.symm

#print axioms GammaUpperProductionCore.jac_actual_multiplication_normal
#print axioms GammaUpperProductionCore.actual_powerdiff_quotient
#print axioms GammaUpperProductionCore.actual_source_ZNSH
end
end GammaUpperProductionCore

namespace GammaUpperActualDet
open Matrix
noncomputable section
variable {R : Type*} [CommRing R]

abbrev I := Fin 9 ⊕ Fin 24
def T (C : Matrix (Fin 9) (Fin 24) R) : Matrix I I R :=
   Matrix.fromBlocks 1 C 0 1
def qRows (q : R) : Matrix I I R :=
   Matrix.fromBlocks (q • (1 : Matrix (Fin 9) (Fin 9) R)) 0 0 1

theorem T_det_one (C : Matrix (Fin 9) (Fin 24) R) : (T C).det=1 := by
  rw [T,Matrix.det_fromBlocks_zero₂₁]
  simp
theorem qRows_det (q : R) : (qRows q).det=q^9 := by
  rw [qRows,Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul,Fintype.card_fin]
  simp

theorem actual_matrix_rows_det (q : R) (C : Matrix (Fin 9) (Fin 24) R)
    (M N : Matrix I I R) (h : T C * M = qRows q * N) :
    M.det = q^9 * N.det := by
  have hh := congrArg Matrix.det h
  simpa only [Matrix.det_mul,T_det_one,qRows_det,one_mul] using hh

theorem actual_matrix_rows_signed_det (q sg : R) (C : Matrix (Fin 9) (Fin 24) R)
    (M N : Matrix I I R) (h : T C * M = qRows q * N) (hs : sg*sg=1) :
    M.det = (q^9*sg)*(sg*N.det) := by
  rw [actual_matrix_rows_det q C M N h]
  calc
    q^9*N.det = q^9*((sg*sg)*N.det) := by rw [hs,one_mul]
    _ = (q^9*sg)*(sg*N.det) := by ring

theorem actual_chain_det {S : Type*} [Fintype S]
    (m n : S → Matrix I I R) (q sg : S → R) (w : S→Nat)
    (C : S → Matrix (Fin 9) (Fin 24) R)
    (hh : ∀ i, T (C i) * m i = qRows (q i) * n i)
    (hs : ∀ i, sg i * sg i = 1) :
    (∏ i, (m i).det ^ w i) =
      (∏ i, ((q i)^9 * sg i)^w i) * (∏ i, (sg i*(n i).det)^w i) := by
  have h' (i : S) : (m i).det = ((q i)^9 * sg i)*(sg i*(n i).det) :=
    actual_matrix_rows_signed_det (q i) (sg i) (C i) (m i) (n i) (hh i) (hs i)
  simp_rw [h',mul_pow]
  exact Finset.prod_mul_distrib
#print axioms GammaUpperActualDet.actual_matrix_rows_det
#print axioms GammaUpperActualDet.actual_chain_det
end
end GammaUpperActualDet

open Polynomial
namespace GammaActualUpperRemainders
noncomputable section
variable {K : Type*} [CommRing K]

theorem mk_rem_eq (D p : K[X]) : AdjoinRoot.mk D (p %ₘ D)=AdjoinRoot.mk D p := by
  have h := congrArg (AdjoinRoot.mk D) (Polynomial.modByMonic_add_div p D)
  simpa [map_add,map_mul,AdjoinRoot.mk_self] using h

theorem rem_C_mul (D : K[X]) (hD : D.Monic) (q : K) (p : K[X]) :
    (C q*p) %ₘ D = C q*(p %ₘ D) := by
  let r := AdjoinRoot.mk D
  let m := AdjoinRoot.modByMonicHom hD
  change m (r (C q*p))= C q * m (r p)
  rw [map_mul,AdjoinRoot.mk_C]
  have h : AdjoinRoot.of D q * r p = q • r p := by
    rw [Algebra.smul_def]
    rfl
  rw [h,m.map_smul,Polynomial.smul_eq_C_mul]

theorem actual_upper_row_step (D f v E ef : K[X]) (hD : D.Monic)
    (q w : K) (hf : f %ₘ D=C q*ef) (hv : v %ₘ D=C q*E) :
    (X*v-C w*f) %ₘ D = C q*((X*E-C w*ef) %ₘ D) := by
  let mk := AdjoinRoot.mk D
  have hur : mk f=mk (C q*ef) := by rw [←hf,mk_rem_eq]
  have hu : mk v=mk (C q*E) := by rw [←hv,mk_rem_eq]
  have he : mk (X*v-C w*f)=mk (C q*(X*E-C w*ef)) := by
    simp only [map_sub,map_mul,hur,hu]
    ring
  have hx := congrArg (AdjoinRoot.modByMonicHom hD) he
  simpa only [mk,AdjoinRoot.modByMonicHom_mk,rem_C_mul D hD q] using hx

def row (f : K[X]) (v : K[X]) : K[X] :=
   X*v-C (v.coeff 32)*f
def error (D : K[X]) (Ef : K[X]) (v : K[X]) (e : K[X]) : K[X] :=
   (X*e-C (v.coeff 32)*Ef) %ₘ D
def iterateRows (D f Ef v0 e0 : K[X]) : ℕ→K[X] × K[X]
  | 0 => (v0,e0)
  | n+1 => let p := iterateRows D f Ef v0 e0 n
           (row f p.1,error D Ef p.1 p.2)

theorem actual_rows_inductive (D f Ef v0 e0 : K[X]) (hD : D.Monic) (q : K)
    (hf : f %ₘ D=C q*Ef) (h0 : v0 %ₘ D=C q*e0) (n : ℕ) :
    (iterateRows D f Ef v0 e0 n).1 %ₘ D=C q*(iterateRows D f Ef v0 e0 n).2 := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact actual_upper_row_step D f _ _ Ef hD q _ hf ih

#print axioms GammaActualUpperRemainders.actual_rows_inductive
end
end GammaActualUpperRemainders

namespace GammaActualUpperRemainders
open Polynomial
noncomputable section
variable {K : Type*} [CommRing K] [Nontrivial K]

theorem actual_upper_row_bound (f v : K[X]) (hf : f.Monic) (hd : f.natDegree=33)
    (hv : v.natDegree < 33) : (row f v).natDegree < 33 := by
  apply Nat.lt_succ_of_le
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [row,coeff_sub,coeff_X_mul,coeff_C_mul]
  by_cases hj : j=32
  · subst j
    have h : f.coeff 33=1 := (congrArg f.coeff hd.symm).trans
      (Polynomial.coeff_natDegree.trans hf)
    simp [h]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : v.natDegree < j),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j+1),
      mul_zero,sub_zero]

theorem actual_rows_bounded (D f Ef v0 e0 : K[X]) (hf : f.Monic)
    (hd : f.natDegree=33) (hv0 : v0.natDegree < 33) (n : ℕ) :
    (iterateRows D f Ef v0 e0 n).1.natDegree < 33 := by
  induction n with
  | zero => exact hv0
  | succ n ih => exact actual_upper_row_bound f _ hf hd ih

theorem actual_upper_monic_product_mk (f v : K[X]) :
    AdjoinRoot.mk f (row f v)=AdjoinRoot.mk f (X*v) := by
    simp [row, map_sub,map_mul,AdjoinRoot.mk_self]

theorem actual_rows_product_mk (D f Ef v0 e0 : K[X]) (n : ℕ) :
    AdjoinRoot.mk f (iterateRows D f Ef v0 e0 n).1 =
      AdjoinRoot.mk f (v0*X^n) := by
  induction n with
  | zero => simp [iterateRows]
  | succ n ih =>
    change AdjoinRoot.mk f (row f (iterateRows D f Ef v0 e0 n).1) = _
    rw [actual_upper_monic_product_mk,map_mul,ih,pow_succ]
    simp only [map_mul,map_pow]
    ring

theorem actual_rows_mod_f (D f Ef v0 e0 : K[X]) (hf : f.Monic)
    (hd : f.natDegree=33) (hv0 : v0.natDegree < 33) (n : ℕ) :
    (iterateRows D f Ef v0 e0 n).1 = (v0*X^n) %ₘ f := by
  have h := congrArg (AdjoinRoot.modByMonicHom hf) (actual_rows_product_mk D f Ef v0 e0 n)
  simp only [AdjoinRoot.modByMonicHom_mk] at h
  rw [(Polynomial.modByMonic_eq_self_iff hf).2] at h
  · exact h
  · have hb := actual_rows_bounded D f Ef v0 e0 hf hd hv0 n
    rw [degree_eq_natDegree hf.ne_zero,hd]
    calc
      _  ≤  ((iterateRows D f Ef v0 e0 n).1.natDegree : WithBot Nat) := Polynomial.degree_le_natDegree
      _ < _ := by exact_mod_cast hb

#print axioms GammaActualUpperRemainders.actual_rows_mod_f
#print axioms GammaActualUpperRemainders.actual_rows_bounded
end
end GammaActualUpperRemainders

namespace GammaActualUpperCoeffMatrix
open Polynomial Matrix GammaUpperActualDet GammaActualUpperRemainders
noncomputable section
variable {K : Type*} [CommRing K] [Nontrivial K]

def remLin (D : K[X]) (hD : D.Monic) : K[X] →ₗ[K] K[X] :=
   (AdjoinRoot.modByMonicHom hD).comp (AdjoinRoot.mkₐ D).toLinearMap
theorem remLin_apply (D : K[X]) (hD : D.Monic) (p : K[X]) :
    remLin D hD p = p %ₘ D := by
  exact AdjoinRoot.modByMonicHom_mk hD p

theorem coeff_rem_split (D : K[X]) (hD : D.Monic) (hd : D.natDegree=9)
    (v : K[X]) (hv : v.natDegree < 33) (i : Fin 9) :
    (v %ₘ D).coeff i.val =
      v.coeff i.val + ∑ j : Fin 24, (X^(9+j.val) %ₘ D).coeff i.val*v.coeff (9+j.val) := by
  have hV := Polynomial.as_sum_range_C_mul_X_pow' v hv
  have he := congrArg (fun w : K[X] => (remLin D hD w).coeff i.val) hV
  simp only [map_sum,remLin_apply,Polynomial.finsetSum_coeff,rem_C_mul D hD,Polynomial.coeff_C_mul] at he
  rw [show 33=9+24 by decide, Finset.sum_range_add] at he
  have hA : (∑ j ∈ Finset.range 9, v.coeff j*((X^j : K[X]) %ₘ D).coeff i.val) = v.coeff i.val := by
    have hx (j : ℕ) (hj : j < 9) : (X^j : K[X]) %ₘ D = X^j := by
      apply (Polynomial.modByMonic_eq_self_iff hD).2
      rw [Polynomial.degree_X_pow,Polynomial.degree_eq_natDegree hD.ne_zero,hd]
      exact_mod_cast hj
    trans (∑ j ∈ Finset.range 9, if j=i.val then v.coeff i.val else 0)
    · apply Finset.sum_congr rfl
      intro j hj
      rw [hx j (Finset.mem_range.mp hj),Polynomial.coeff_X_pow]
      by_cases h : j=i.val
      · simp [h]
      · simp [h,Ne.symm h]
    · rw [Finset.sum_ite_eq']
      simp [i.isLt]
  rw [hA] at he
  rw [he]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j : Nat =>
     (X^(9+j) %ₘ D).coeff i.val*v.coeff (9+j))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm]

def Cfixed (D : K[X]) : Matrix (Fin 9) (Fin 24) K :=
    fun i j => (X^(9+j.val) %ₘ D).coeff i.val
def oldIndex (i : GammaUpperActualDet.I) : ℕ :=
  Sum.elim Fin.val (fun j => 9+j.val) i

def actualM (v : Fin 33→K[X]) : Matrix GammaUpperActualDet.I (Fin 33) K :=
   fun i j => (v j).coeff (oldIndex i)
def actualN (v e : Fin 33→K[X]) : Matrix GammaUpperActualDet.I (Fin 33) K :=
   fun i j => Sum.elim (fun a : Fin 9 => (e j).coeff a.val)
     (fun b : Fin 24 => (v j).coeff (9+b.val)) i

theorem every_actual_matrix_row (D : K[X]) (hD : D.Monic) (hd : D.natDegree=9)
    (q : K) (v e : Fin 33→K[X]) (hv : ∀ j,(v j).natDegree < 33)
    (he : ∀ j,v j %ₘ D = C q * e j) :
    T (Cfixed D) * actualM v = qRows q * actualN v e := by
  ext i j
  cases i with
  | inl i =>
    have hc := coeff_rem_split D hD hd (v j) (hv j) i
    rw [he,Polynomial.coeff_C_mul] at hc
    simpa [T,qRows,Cfixed,actualM,actualN,oldIndex,Matrix.mul_apply,Fintype.sum_sum_type,
      Matrix.one_apply,ite_mul] using hc.symm
  | inr i =>
    simp [T,qRows,actualM,actualN,oldIndex,Matrix.mul_apply,Fintype.sum_sum_type,
      Matrix.one_apply,ite_mul]

#print axioms GammaActualUpperCoeffMatrix.coeff_rem_split
#print axioms GammaActualUpperCoeffMatrix.every_actual_matrix_row
end
end GammaActualUpperCoeffMatrix


namespace GammaActualUpperSlots
open Polynomial Matrix GammaUpperActualDet GammaActualUpperCoeffMatrix GammaActualUpperRemainders GammaActualQuotientMul
noncomputable section
variable {K : Type*} [CommRing K] [Nontrivial K]
abbrev I := GammaUpperActualDet.I
def slotCol : I ≃ Fin 33 := finSumFinEquiv
@[simp] theorem slotColVal (i : I) : (slotCol i).val=oldIndex i := by
  cases i <;> rfl

def slotM (v : Fin 33→K[X]) : Matrix I I K := fun i j=>actualM v i (slotCol j)
def slotN (v e : Fin 33→K[X]) : Matrix I I K := fun i j=>actualN v e i (slotCol j)

theorem actual_square_row_relation (D : K[X]) (hD : D.Monic) (hd : D.natDegree=9)
    (q : K) (v e : Fin 33→K[X]) (hv : ∀ j,(v j).natDegree < 33)
    (he : ∀ j,v j %ₘ D=C q*e j) :
    T (Cfixed D)*slotM v=qRows q*slotN v e := by
  ext i j
  exact congrFun (congrFun (every_actual_matrix_row D hD hd q v e hv he) i) (slotCol j)

def slotEquiv (f : K[X]) (hd : f.natDegree=33) : I≃ Fin f.natDegree :=
  slotCol.trans (finCongr hd.symm)
@[simp] theorem slotEquivVal (f : K[X]) (hd : f.natDegree=33) (i : I) :
    (slotEquiv f hd i).val=oldIndex i := by
  rw [←slotColVal]
  rfl

theorem slotM_actual_columns (D f Ef v0 e0 : K[X]) (hf : f.Monic)
    (hd : f.natDegree=33) (hv0 : v0.natDegree < 33) :
    slotM (fun j : Fin 33 => (iterateRows D f Ef v0 e0 j.val).1) =
      (matQ f hf (AdjoinRoot.mk f v0)).submatrix (slotEquiv f hd) (slotEquiv f hd) := by
  ext i j
  rw [Matrix.submatrix_apply,matrix_actual_rem_column]
  simp only [slotM,actualM,slotColVal,slotEquivVal]
  rw [actual_rows_mod_f D f Ef v0 e0 hf hd hv0]

theorem every_actual_slot_det (D f Ef v0 e0 : K[X]) (hD : D.Monic)
    (hd : D.natDegree=9) (hf : f.Monic) (hfdeg : f.natDegree=33)
    (hv0 : v0.natDegree < 33) (q : K) (hEf : f %ₘ D=C q*Ef)
    (he0 : v0 %ₘ D=C q*e0) :
    (matQ f hf (AdjoinRoot.mk f v0)).det =
      q^9 * (slotN (fun j : Fin 33 => (iterateRows D f Ef v0 e0 j.val).1)
                       (fun j : Fin 33 => (iterateRows D f Ef v0 e0 j.val).2)).det := by
  let v : Fin 33→K[X] := fun j => (iterateRows D f Ef v0 e0 j.val).1
  let e : Fin 33→K[X] := fun j => (iterateRows D f Ef v0 e0 j.val).2
  have h :=
    actual_square_row_relation D hD hd q v e
      (fun j => actual_rows_bounded D f Ef v0 e0 hf hfdeg hv0 j.val)
      (fun j => actual_rows_inductive D f Ef v0 e0 hD q hEf he0 j.val)
  have hdet := actual_matrix_rows_det q (Cfixed D) (slotM v) (slotN v e) h
  rw [slotM_actual_columns D f Ef v0 e0 hf hfdeg hv0,
    Matrix.det_submatrix_equiv_self] at hdet
  exact hdet

#print axioms GammaActualUpperSlots.slotM_actual_columns
#print axioms GammaActualUpperSlots.every_actual_slot_det
end
end GammaActualUpperSlots

namespace GammaActualUpperFinalChain
open Polynomial Matrix GammaActualQuotientMul GammaActualUpperSlots GammaActualUpperRemainders
open GammaUpperProductionCore
noncomputable section
variable {K : Type*} [CommRing K] [Nontrivial K]
def gammaDet (f : K[X]) (hf : f.Monic) : AdjoinRoot f→*K :=
    (Matrix.detMonoidHom : Matrix (Fin f.natDegree) (Fin f.natDegree) K→*K).comp
      (matQ f hf).toMonoidHom

def slotDet (D f Ef v0 e0 : K[X]) : K :=
  (slotN (fun j : Fin 33 => (iterateRows D f Ef v0 e0 j.val).1)
    (fun j : Fin 33 => (iterateRows D f Ef v0 e0 j.val).2)).det

theorem actual_weighted_determinants {ι : Type*} [Fintype ι]
    (f : K[X]) (hf : f.Monic) (hfd : f.natDegree=33)
    (D Ef v0 e0 : ι→K[X]) (q sg : ι→K) (w : ι→Nat)
    (hD : ∀ i,(D i).Monic) (hDd : ∀ i,(D i).natDegree=9)
    (hv0 : ∀ i,(v0 i).natDegree<33)
    (hEf : ∀ i,f %ₘ (D i)=C (q i)*Ef i)
    (he0 : ∀ i,v0 i %ₘ (D i)=C (q i)*e0 i)
    (hs : ∀ i,sg i*sg i=1) :
    let α := ∏ i, (AdjoinRoot.mk f (v0 i))^w i
    let B := ∏ i, ((q i)^9*sg i)^w i
    let n := ∏ i, (sg i * slotDet (D i) f (Ef i) (v0 i) (e0 i))^w i
    (matQ f hf α).det=B*n := by
  dsimp only
  let χ := gammaDet f hf
  change χ (∏ i, (AdjoinRoot.mk f (v0 i))^w i) = _
  rw [map_prod]
  simp_rw [map_pow]
  have h (i : ι) :
      χ (AdjoinRoot.mk f (v0 i)) =
        ((q i)^9*sg i)*(sg i*slotDet (D i) f (Ef i) (v0 i) (e0 i)) := by
    change (matQ f hf (AdjoinRoot.mk f (v0 i))).det = _
    rw [every_actual_slot_det (D i) f (Ef i) (v0 i) (e0 i) (hD i) (hDd i) hf hfd
      (hv0 i) (q i) (hEf i) (he0 i)]
    unfold slotDet
    nth_rewrite 1 [← one_mul (q i^9 * (slotN _ _).det),← hs i]
    ring
  simp_rw [h,mul_pow]
  exact Finset.prod_mul_distrib

theorem actual_upper_from_slots {ι : Type*} [Fintype ι]
    (f : K[X]) (hf : f.Monic) (hfd : f.natDegree=33)
    (D Ef v0 e0 : ι→K[X]) (q sg : ι→K) (w : ι→Nat)
    (hD : ∀ i,(D i).Monic) (hDd : ∀ i,(D i).natDegree=9)
    (hv0 : ∀ i,(v0 i).natDegree<33)
    (hEf : ∀ i,f %ₘ (D i)=C (q i)*Ef i)
    (he0 : ∀ i,v0 i %ₘ (D i)=C (q i)*e0 i)
    (hs : ∀ i,sg i*sg i=1)
    (g : K[X]) (eps : K) (hE : eps^6=1) (hfEq : f=g^3-GammaActualUpperPE.Pe eps)
    (phi : Fin f.natDegree→K) :
    let α := ∏ i, (AdjoinRoot.mk f (v0 i))^w i
    let B := ∏ i, ((q i)^9*sg i)^w i
    let n := ∏ i, (sg i*slotDet (D i) f (Ef i) (v0 i) (e0 i))^w i
    let x := AdjoinRoot.mk f (C eps+C 18*X)
    let G := AdjoinRoot.mk f g
    let H := obs f hf α phi 1
    let S := obs f hf α phi x
    let W := obs f hf α phi G
    let K3 := powerdiff f hf α phi G 2
    let K6 := powerdiff f hf α phi x 5
    4*(3*H*W)^3-S^6+H^6=n*((108*H^3*K3-K6)*B) := by
  dsimp only
  exact actual_source_ZNSH f hf g eps hE hfEq _ phi _ _
    (actual_weighted_determinants f hf hfd D Ef v0 e0 q sg w hD hDd hv0 hEf he0 hs)

#print axioms GammaActualUpperFinalChain.actual_weighted_determinants
#print axioms GammaActualUpperFinalChain.actual_upper_from_slots
end
end GammaActualUpperFinalChain
namespace GammaActualUpperCRT
open Polynomial GammaActualUpperRemainders
noncomputable section
variable {K : Type*} [CommRing K]
theorem base_alpha_remainder (D p tail : K[X]) (hD : D.Monic) (q : K) :
  (p - p %ₘ D + C q*tail) %ₘ D=C q*(tail %ₘ D) := by
  have h : AdjoinRoot.mk D (p - p %ₘ D + C q*tail)=AdjoinRoot.mk D (C q*tail) := by
    simp only [map_add,map_sub,mk_rem_eq,sub_self,zero_add]
  have hh := congrArg (AdjoinRoot.modByMonicHom hD) h
  simpa only [AdjoinRoot.modByMonicHom_mk,rem_C_mul D hD q] using hh

def cubeHigh {S : Type*} [CommRing S] (Y W q : S) : S :=
  3*Y^2*W+3*q*Y*W^2+q^2*W^3

theorem actual_CRT_scalar {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q h t : ι→S) (c : ι→S) (g0 tail Y : S) (i : ι)
    (hi : g0+c i=Y)
    (hinv : (∏ j ∈ Finset.univ.erase i, q j)*h i=1+q i*t i) :
    let Qi := fun j => ∏ k ∈ Finset.univ.erase j, q k
    let Qij := fun j => ∏ k ∈ (Finset.univ.erase j).erase i, q k
    let g := g0 + (∑ j, c j*h j*Qi j) + (∏ j, q j)*tail
    let w := c i*t i + Qi i*tail + ∑ j ∈ Finset.univ.erase i, c j*h j*Qij j
    g=Y+q i*w := by
  classical
  dsimp only
  let Φ := fun j => c j*h j*(∏ k ∈ Finset.univ.erase j, q k)
  have hsum : ∑ j, Φ j = Φ i + ∑ j ∈ Finset.univ.erase i, Φ j := by
    exact (Finset.add_sum_erase Finset.univ Φ (Finset.mem_univ i)).symm
  change g0+(∑j, Φ j)+(∏j, q j)*tail = _
  rw [hsum]
  have hprod : (∏ j, q j) = q i*(∏ j ∈ Finset.univ.erase i,q j) :=
      (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)).symm
  rw [hprod]
  have hΦ : Φ i=c i*(1+q i*t i) := by
    unfold Φ
    rw [mul_assoc,mul_comm (h i),hinv]
  rw [hΦ]
  have hsum' : (∑ j ∈ Finset.univ.erase i, Φ j) =
      q i*(∑ j ∈ Finset.univ.erase i, c j*h j*∏ k ∈ (Finset.univ.erase j).erase i,q k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hji := Finset.ne_of_mem_erase hj
    have hi' : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji,Finset.mem_univ i⟩
    unfold Φ
    rw [←Finset.mul_prod_erase _ q hi']
    ring
  rw [hsum',← hi]
  ring

theorem actual_f_remainder (D g Pe E w y : K[X]) (hD : D.Monic) (q : K)
    (hg : AdjoinRoot.mk D g=AdjoinRoot.mk D y+(AdjoinRoot.of D q)*(AdjoinRoot.mk D w))
    (hy : (y^3-Pe) %ₘ D=C q*E) :
    (g^3-Pe) %ₘ D=C q*((E+cubeHigh y w (C q)) %ₘ D) := by
  let φ := AdjoinRoot.mk D
  have hc : φ (C q)=AdjoinRoot.of D q := AdjoinRoot.mk_C q
  have hŷ := congrArg φ hy
  rw [mk_rem_eq, map_sub, map_pow, map_mul] at hŷ
  have hh : φ (g^3-Pe)=φ (C q*(E+cubeHigh y w (C q))) := by
    unfold cubeHigh
    simp only [map_pow,map_sub,map_add,map_mul,map_natCast]
    have h3 : φ (3 : K[X]) = 3 := map_ofNat φ 3
    rw [hg,← hc,h3]
    linear_combination hŷ
  have hx := congrArg (AdjoinRoot.modByMonicHom hD) hh
  simpa only [φ,AdjoinRoot.modByMonicHom_mk,rem_C_mul D hD q] using hx

#print axioms GammaActualUpperCRT.base_alpha_remainder
#print axioms GammaActualUpperCRT.actual_CRT_scalar
#print axioms GammaActualUpperCRT.actual_f_remainder
end
end GammaActualUpperCRT

namespace GammaActualUpperJoined
open Polynomial AdjoinRoot GammaActualUpperCRT GammaActualUpperFinalChain
open GammaActualQuotientMul GammaUpperProductionCore
noncomputable section
variable {K : Type*} [CommRing K] [Nontrivial K]
theorem actual_upper_from_lower_portal {ι : Type*} [Fintype ι]
    (g : K[X]) (eps : K) (heps : eps^6=1)
    (D Y E W p tail : ι→K[X]) (q sg : ι→K) (wt : ι→Nat)
    (hD : ∀i,(D i).Monic) (hDd : ∀i,(D i).natDegree=9)
    (hf : (g^3-GammaActualUpperPE.Pe eps).Monic)
    (hfd : (g^3-GammaActualUpperPE.Pe eps).natDegree=33)
    (hv0 : ∀i,(p i-p i %ₘ D i+C (q i)*tail i).natDegree<33)
    (hY : ∀i,(Y i^3-GammaActualUpperPE.Pe eps)%ₘ D i=C (q i)*E i)
    (hG : ∀i,mk (D i) g=mk (D i) (Y i)+of (D i) (q i)*mk (D i) (W i))
    (hs : ∀i,sg i*sg i=1)
    (phi : Fin ((g^3-GammaActualUpperPE.Pe eps).natDegree)→K) :
    let f := g^3-GammaActualUpperPE.Pe eps
    let v0 := fun i => p i-p i%ₘ D i+C (q i)*tail i
    let e0 := fun i => tail i %ₘ D i
    let Ef := fun i => (E i+cubeHigh (Y i) (W i) (C (q i)))%ₘ D i
    let α := ∏ i,(mk f (v0 i))^wt i
    let B := ∏ i,((q i)^9*sg i)^wt i
    let n := ∏ i,(sg i*slotDet (D i) f (Ef i) (v0 i) (e0 i))^wt i
    let x := mk f (C eps+C 18*X)
    let G := mk f g
    let H := obs f hf α phi 1
    let S := obs f hf α phi x
    let Wg := obs f hf α phi G
    let K3 := powerdiff f hf α phi G 2
    let K6 := powerdiff f hf α phi x 5
    4*(3*H*Wg)^3-S^6+H^6=n*((108*H^3*K3-K6)*B) := by
  dsimp only
  exact actual_upper_from_slots _ hf hfd D _ _ _ q sg wt hD hDd hv0
    (fun i => actual_f_remainder (D i) g _ (E i) (W i) (Y i) (hD i) (q i) (hG i) (hY i))
    (fun i => base_alpha_remainder (D i) (p i) (tail i) (hD i) (q i))
    hs g eps heps rfl phi
#print axioms GammaActualUpperJoined.actual_upper_from_lower_portal
end
end GammaActualUpperJoined
