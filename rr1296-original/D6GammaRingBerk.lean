import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
set_option maxRecDepth 1024
set_option maxHeartbeats 350000
namespace D6GammaBerkMath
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

end D6GammaBerkMath

namespace D6GammaBerkMath
theorem border1_regular {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (B : Matrix n (Fin 1) K) (C : Matrix (Fin 1) n K) (d : K)
    (ha : IsLeftRegular A.det) :
    (Matrix.fromBlocks A B C (fun _ _ : Fin 1 => d)).det =
      A.det*d-(C * A.adjugate * B) 0 0 := by
  let D : Matrix (Fin 1) (Fin 1) K := fun _ _ => d
  let F := Matrix.fromBlocks A B C D
  let G := Matrix.fromBlocks (1 : Matrix n n K) (-(A.adjugate*B)) (0 : Matrix (Fin 1) n K)
     (A.det • (1 : Matrix (Fin 1) (Fin 1) K))
  have E : F*G=Matrix.fromBlocks A (0 : Matrix n (Fin 1) K) C (-(C*A.adjugate*B)+A.det • D) := by
    simp [F,G,Matrix.fromBlocks_multiply,← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.mul_smul]
  have H := congrArg Matrix.det E
  change (F*G).det = _ at H
  rw [Matrix.det_mul,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fin_one] at H
  have hG : G.det=A.det := by simp [G,Matrix.det_fromBlocks_zero₂₁]
  rw [hG] at H
  apply ha
  change A.det * F.det = A.det * _
  rw [mul_comm A.det F.det,H]
  congr 1
  change -(C * A.adjugate * B) 0 0 + A.det*d = _
  ring
open Polynomial in
theorem charBorder {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n K) (v : Matrix (Fin 1) n K) (w : Matrix n (Fin 1) K) (D₀ : Matrix (Fin 1) (Fin 1) K) :
    (Matrix.fromBlocks R w v D₀).charpoly =
         (X-C (D₀ 0 0))*R.charpoly - ((v.map C)*(Matrix.charmatrix R).adjugate*(w.map C)) 0 0 := by
  rw [Matrix.charpoly,Matrix.charmatrix_fromBlocks]
  have D : Matrix.charmatrix D₀ = fun _ _ => (X-C (D₀ 0 0) : K[X]) := by
    apply Matrix.ext
    intro i j
    rw [show i=0 from Subsingleton.elim _ _,show j=0 from Subsingleton.elim _ _]
    exact Matrix.charmatrix_apply_eq (M := D₀) (i := 0)
  rw [D]
  rw [border1_regular (Matrix.charmatrix R) (-(w.map C)) (-(v.map C)) (X-C (D₀ 0 0))]
  · simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, mul_comm]
    rfl
 
  · exact R.charpoly_monic.isRegular.left

open Polynomial Matrix in
theorem constantSandwichCoeff {K : Type*} [CommRing K] {a b n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix a n K) (A : Matrix n n K[X]) (R : Matrix n b K) (i : a) (j : b) (k : Nat) :
    ((L.map C * A * R.map C) i j).coeff k = (L * (matPolyEquiv A).coeff k * R) i j := by
  simp only [Matrix.mul_apply,Matrix.map_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_mul_C,
    Polynomial.coeff_C_mul,matPolyEquiv_coeff_apply]
open Polynomial in
theorem charBorderCoeff_succ {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n K) (v : Matrix (Fin 1) n K) (w : Matrix n (Fin 1) K)
    (D₀ : Matrix (Fin 1) (Fin 1) K) (k : Nat) :
    (Matrix.fromBlocks R w v D₀).charpoly.coeff (k+1) =
      R.charpoly.coeff k - D₀ 0 0 * R.charpoly.coeff (k+1) -
        (v * (adjPoly R).coeff (k+1) * w) 0 0 := by
  rw [charBorder,Polynomial.coeff_sub,sub_mul,Polynomial.coeff_sub,mul_comm X R.charpoly,
      Polynomial.coeff_mul_X,Polynomial.coeff_C_mul,constantSandwichCoeff]
  rfl
open Polynomial in
theorem charBorderCoeff_zero {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n K) (v : Matrix (Fin 1) n K) (w : Matrix n (Fin 1) K)
    (D₀ : Matrix (Fin 1) (Fin 1) K) :
    (Matrix.fromBlocks R w v D₀).charpoly.coeff 0 =
      - D₀ 0 0 * R.charpoly.coeff 0 - (v * (adjPoly R).coeff 0 * w) 0 0 := by
  rw [charBorder,Polynomial.coeff_sub,sub_mul,Polynomial.coeff_sub,mul_comm X R.charpoly,
      Polynomial.coeff_mul_X_zero,Polynomial.coeff_C_mul,constantSandwichCoeff]
  simp only [zero_sub,neg_mul,adjPoly]

open Polynomial in
theorem prefixMulCancel {K : Type*} [CommRing K] (a b c : K[X]) (L : Nat)
    (ha : a.coeff 0=1)
    (H : ∀ j≤L, (a*b).coeff j=(a*c).coeff j) :
    ∀ j≤L, b.coeff j=c.coeff j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have G := H j hj
    simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ', Nat.sub_zero,ha,one_mul] at G
    have E :
        (∑ i ∈ Finset.range j, a.coeff (i+1)*b.coeff (j-(i+1))) =
          ∑ i ∈ Finset.range j, a.coeff (i+1)*c.coeff (j-(i+1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [ih (j-(i+1)) (by omega) (by omega)]
    rw [E] at G
    exact add_left_cancel G

open scoped BigOperators
theorem adjPoly_coeff_window {K : Type*} [CommRing K] [Nontrivial K] {n : Type*}
    [Fintype n] [DecidableEq n] (M : Matrix n n K) (e : Nat) (he : e ≤ Fintype.card n) :
    (adjPoly M).coeff e =
      ∑ i ∈ Finset.range (Fintype.card n-e), M.charpoly.coeff (e+i+1) • M^i := by
  have H : (adjPoly M).coeff (e+(Fintype.card n-e))=0 := by
    rw [Nat.add_sub_of_le he]
    exact adjPoly_above M
  rw [adjPoly_horner M e (Fintype.card n-e) H,adjHorner_sum]
theorem charBorderCoeff_moments {K : Type*} [CommRing K] [Nontrivial K] {n : Type*}
    [Fintype n] [DecidableEq n] (R : Matrix n n K) (v : Matrix (Fin 1) n K)
    (w : Matrix n (Fin 1) K) (D : Matrix (Fin 1) (Fin 1) K) (e : Nat)
    (he : e ≤ Fintype.card n) :
    (Matrix.fromBlocks R w v D).charpoly.coeff e =
      (if e=0 then 0 else R.charpoly.coeff (e-1)) -
      D 0 0*R.charpoly.coeff e -
      ∑ i ∈ Finset.range (Fintype.card n-e), R.charpoly.coeff (e+i+1) * (v*R^i*w) 0 0 := by
  have step :
      (v*(adjPoly R).coeff e*w) 0 0 =
        ∑ i ∈ Finset.range (Fintype.card n-e), R.charpoly.coeff (e+i+1) * (v*R^i*w) 0 0 := by
    rw [adjPoly_coeff_window R e he]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  cases e with
  | zero =>
    rw [charBorderCoeff_zero,step]
    simp only [if_true,zero_sub,neg_mul]
  | succ k =>
    rw [charBorderCoeff_succ,step]
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]

open Polynomial in
def revCoeff {K : Type*} [Semiring K] (p : K[X]) (d i : Nat) : K :=
  if i≤d then p.coeff (d-i) else 0
def berkColumn {K : Type*} [CommRing K] {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n K) (v : Matrix (Fin 1) n K) (w : Matrix n (Fin 1) K)
    (D : Matrix (Fin 1) (Fin 1) K) : Nat → K
  | 0 => 1
  | 1 => -(D 0 0)
  | i+2 => - (v*R^i*w) 0 0
theorem charBerkToep {K : Type*} [CommRing K] [Nontrivial K] {n : Type*}
    [Fintype n] [DecidableEq n] (R : Matrix n n K) (v : Matrix (Fin 1) n K)
    (w : Matrix n (Fin 1) K) (D : Matrix (Fin 1) (Fin 1) K) (e : Nat)
    (he : e ≤ Fintype.card n) :
    (Matrix.fromBlocks R w v D).charpoly.coeff e =
      ∑ j ∈ Finset.range (Fintype.card n-e+2),
        revCoeff R.charpoly (Fintype.card n) (Fintype.card n-e+1-j)*berkColumn R v w D j := by
  let m := Fintype.card n
  let q := m-e
  change e≤m at he
  change _ = ∑ j ∈ Finset.range (q+2), revCoeff R.charpoly m (q+1-j)*berkColumn R v w D j
  rw [charBorderCoeff_moments R v w D e he,Finset.sum_range_succ',Finset.sum_range_succ']
  have h10 : revCoeff R.charpoly m (q+1-0) =
      (if e=0 then 0 else R.charpoly.coeff (e-1)) := by
    unfold revCoeff
    by_cases hz : e=0
    · rw [if_pos hz,if_neg]
      dsimp [q]
      omega
    · rw [if_neg hz,if_pos]
      · congr 1
        dsimp [q]
        omega
      · dsimp [q]
        omega
  have h11 : revCoeff R.charpoly m (q+1-(0+1))=R.charpoly.coeff e := by
    unfold revCoeff
    rw [if_pos]
    · congr 1
      dsimp [q]
      omega
    · dsimp [q]
      omega
  have hsum : (∑ i ∈ Finset.range q,
    revCoeff R.charpoly m (q+1-(i+1+1))*berkColumn R v w D (i+1+1)) =
      -(∑ i ∈ Finset.range q, R.charpoly.coeff (e+i+1)*(v*R^i*w) 0 0) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hlt := Finset.mem_range.mp hi
    unfold revCoeff
    rw [if_pos]
    · have E : m-(q+1-(i+1+1))=e+i+1 := by dsimp [q] at *; omega
      rw [E]
      simp only [berkColumn,mul_neg]
    · dsimp [q] at *
      omega
  rw [hsum,h11,h10]
  simp only [berkColumn,mul_neg,mul_one]
  change _ - _ - _ = -_ + -_ + _
  ring
#print axioms charBerkToep
#print axioms charBorderCoeff_moments

#print axioms prefixMulCancel

#print axioms charBorder
#print axioms charBorderCoeff_succ
#print axioms charBorderCoeff_zero

end D6GammaBerkMath


namespace D6GammaRingBerk
variable {BerkRing : Type*} [CommRing BerkRing] [Nontrivial BerkRing]
abbrev V {BerkRing : Type*} := List BerkRing
abbrev M {BerkRing : Type*} := List (V (BerkRing := BerkRing))
def get (x : (V (BerkRing:=BerkRing))) (i : Nat) : BerkRing := (x[i]?).getD 0
def dot (x y : (V (BerkRing:=BerkRing))) : BerkRing := (List.zipWith (·*·) x y).sum
def act (A : (M (BerkRing:=BerkRing))) (x : (V (BerkRing:=BerkRing))) : (V (BerkRing:=BerkRing)) := A.map (fun r => dot r x)
def moment (R : (M (BerkRing:=BerkRing))) (v : (V (BerkRing:=BerkRing))) : Nat → (V (BerkRing:=BerkRing)) → (V (BerkRing:=BerkRing))
  | 0, _ => []
  | n+1, w => -dot v w :: moment R v n (act R w)
def toeplitz (b c : (V (BerkRing:=BerkRing))) : (V (BerkRing:=BerkRing)) :=
  (List.range b.length).map (fun k =>
    ((c.take (k+1)).zipIdx.map (fun (a,j) => a*get b (k-j))).sum)
def berkCore : Nat → (M (BerkRing:=BerkRing)) → (V (BerkRing:=BerkRing))
  | 0, _ => [1]
  | _+1, [] => [1]
  | n+1, r::rs =>
    let R := rs.map (List.drop 1)
    let w := rs.map (fun x => get x 0)
    let b := 1 :: -get r 0 :: moment R (r.drop 1) rs.length w
    toeplitz b (berkCore n R)
def berk (A : (M (BerkRing:=BerkRing))) : (V (BerkRing:=BerkRing)) := berkCore A.length A
theorem moment_length (R : (M (BerkRing:=BerkRing))) (v : (V (BerkRing:=BerkRing))) (n : Nat) (w : (V (BerkRing:=BerkRing))) :
    (moment R v n w).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [moment, ih]
theorem berk_length (A : (M (BerkRing:=BerkRing))) : (berk A).length=A.length+1 := by
  cases A with
  | nil => rfl
  | cons r rs => simp [berk,berkCore,toeplitz,moment_length]
theorem toeplitz_head (b c : (V (BerkRing:=BerkRing))) (hb : b ≠ []) :
    get (toeplitz b c) 0 = get b 0 * get c 0 := by
  cases b with
  | nil => contradiction
  | cons x xs =>
    cases c <;> simp [toeplitz,get,List.range_succ_eq_map,mul_comm]
theorem berkCore_monic (n : Nat) (A : (M (BerkRing:=BerkRing))) : get (berkCore n A) 0=1 := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    cases A with
    | nil => rfl
    | cons r rs =>
      unfold berkCore
      rw [toeplitz_head _ _ (by simp),ih]
      simp [get]
theorem berk_monic (A : (M (BerkRing:=BerkRing))) : get (berk A) 0=1 := berkCore_monic _ _
#print axioms berk_length
#print axioms berk_monic



open scoped BigOperators
theorem get_zero_out (c : (V (BerkRing:=BerkRing))) (j : Nat) (h : c.length ≤ j) : get c j=0 := by
  simp [get,List.getElem?_eq_none h]
theorem list_sum_range (f : Nat→BerkRing) (n : Nat) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
theorem zip_take_repr (c : (V (BerkRing:=BerkRing))) (n : Nat) :
    (c.take n).zipIdx = (List.range (min n c.length)).map (fun i => (get c i,i)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_zipIdx,List.getElem_take,List.getElem_map,List.getElem_range]
    unfold get
    simp [List.getElem?_eq_getElem (by simp at h1; omega : i<c.length)]
theorem toeplitz_get (b c : (V (BerkRing:=BerkRing))) (k : Nat) (hk : k<b.length) :
    get (toeplitz b c) k = ∑ j ∈ Finset.range (k+1), get c (k-j)*get b j := by
  unfold toeplitz get
  rw [List.getElem?_map,List.getElem?_range hk]
  change ((c.take (k+1)).zipIdx.map (fun (a,j) => a*get b (k-j))).sum = _
  rw [zip_take_repr,List.map_map]
  change ((List.range (min (k+1) c.length)).map (fun j => get c j*get b (k-j))).sum = _
  rw [list_sum_range]
  have E : ∑ j ∈ Finset.range (min (k+1) c.length), get c j*get b (k-j) =
      ∑ j ∈ Finset.range (k+1), get c j*get b (k-j) := by
    apply Finset.sum_subset (Finset.range_mono (min_le_left _ _))
    intro j hj hn
    have H := Finset.mem_range.mp hj
    have N : ¬j<min (k+1) c.length := fun h => hn (Finset.mem_range.mpr h)
    rw [get_zero_out c j (by omega),zero_mul]
  rw [E,←Finset.sum_range_reflect (fun j => get c j*get b (k-j))]
  apply Finset.sum_congr rfl
  intro j hj
  have H := Finset.mem_range.mp hj
  have H₁ : k+1-1-j=k-j := by omega
  have H₂ : k-(k-j)=j := by omega
  simp only [H₁,H₂]
  rfl
#print axioms toeplitz_get

def vecList {n : Nat} (v : Fin n → BerkRing) : (V (BerkRing:=BerkRing)) := List.ofFn v
def matList {n : Nat} (A : Matrix (Fin n) (Fin n) BerkRing) : (M (BerkRing:=BerkRing)) := List.ofFn (fun i => vecList (A i))
def tailM {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) : Matrix (Fin n) (Fin n) BerkRing :=
  fun i j => A i.succ j.succ
def rowV {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) : Fin n→BerkRing := fun i => A 0 i.succ
def colV {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) : Fin n→BerkRing := fun i => A i.succ 0
theorem get_vecList {n : Nat} (v : Fin n→BerkRing) (i : Fin n) : get (vecList v) i.val=v i := by
  simp [get,vecList,List.getElem?_ofFn,i.isLt]
theorem dot_vecList {n : Nat} (a b : Fin n→BerkRing) :
    dot (vecList a) (vecList b) = a ⬝ᵥ b := by
  induction n with
  | zero => simp [dot,vecList,dotProduct]
  | succ n ih =>
    simpa only [dot,vecList,List.ofFn_succ,List.zipWith_cons_cons,List.sum_cons,
      dotProduct,Fin.sum_univ_succ] using congrArg (fun s : BerkRing => a 0*b 0+s)
        (ih (fun i : Fin n => a i.succ) (fun i : Fin n => b i.succ))
theorem act_matList {n : Nat} (A : Matrix (Fin n) (Fin n) BerkRing) (w : Fin n→BerkRing) :
    act (matList A) (vecList w) = vecList (A.mulVec w) := by
  unfold act matList
  rw [List.map_ofFn]
  change List.ofFn (fun i => dot (vecList (A i)) (vecList w))=vecList (A.mulVec w)
  simp only [dot_vecList]
  rfl
theorem moment_get_pow {n : Nat} (R : Matrix (Fin n) (Fin n) BerkRing) (v w : Fin n→BerkRing)
    (l i : Nat) (hi : i<l) :
    get (moment (matList R) (vecList v) l (vecList w)) i = -(v ⬝ᵥ (R^i).mulVec w) := by
  induction l generalizing w i with
  | zero => omega
  | succ l ih =>
    cases i with
    | zero => simp [moment,get,dot_vecList]
    | succ i =>
      rw [show get (moment (matList R) (vecList v) (l+1) (vecList w)) (i+1) =
           get (moment (matList R) (vecList v) l (act (matList R) (vecList w))) i by rfl,
           act_matList,ih _ _ (by omega),Matrix.mulVec_mulVec,pow_succ]
theorem matList_head_tail {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) :
    matList A = (A 0 0 :: vecList (rowV A)) :: List.ofFn (fun i : Fin n => vecList (A i.succ)) := by
  simp only [matList,List.ofFn_succ,vecList]
  rfl
theorem listTail_eq {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) :
    (List.ofFn (fun i : Fin n => vecList (A i.succ))).map (List.drop 1) = matList (tailM A) := by
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_def,vecList,List.ofFn_succ,List.drop_succ_cons,List.drop_zero]
  rfl
theorem listFirst_eq {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) :
    (List.ofFn (fun i : Fin n => vecList (A i.succ))).map (fun x => get x 0) = vecList (colV A) := by
  rw [List.map_ofFn]
  congr 1
  funext i
  exact get_vecList _ 0
#print axioms moment_get_pow
#print axioms listTail_eq

def vMat {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) : Matrix (Fin 1) (Fin n) BerkRing := fun _ i => rowV A i
def wMat {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) : Matrix (Fin n) (Fin 1) BerkRing := fun i _ => colV A i
def dMat {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) : Matrix (Fin 1) (Fin 1) BerkRing := fun _ _ => A 0 0
def firstTailEquiv (n : Nat) : Fin n ⊕ Fin 1 ≃ Fin (n+1) where
  toFun := Sum.elim Fin.succ (fun _ => 0)
  invFun := Fin.cases (Sum.inr 0) Sum.inl
  left_inv := by
    intro i
    cases i with
    | inl i => simp
    | inr i => simp [show i=0 from Subsingleton.elim _ _]
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
theorem bordered_reindex {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) :
    (Matrix.fromBlocks (tailM A) (wMat A) (vMat A) (dMat A)).charpoly=A.charpoly := by
  have E : Matrix.fromBlocks (tailM A) (wMat A) (vMat A) (dMat A) =
      Matrix.reindex (firstTailEquiv n).symm (firstTailEquiv n).symm A := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> rfl
  rw [E,Matrix.charpoly_reindex]
def bList {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) : (V (BerkRing:=BerkRing)) :=
  1 :: -(A 0 0) :: moment (matList (tailM A)) (vecList (rowV A)) n (vecList (colV A))
theorem bList_get {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) (j : Nat) (hj : j<n+2) :
    get (bList A) j = D6GammaBerkMath.berkColumn (tailM A) (vMat A) (wMat A) (dMat A) j := by
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ i =>
      change get (moment (matList (tailM A)) (vecList (rowV A)) n (vecList (colV A))) i =
          - (vMat A * tailM A ^ i * wMat A) 0 0
      rw [moment_get_pow _ _ _ _ _ (by omega),Matrix.dotProduct_mulVec]
      rfl
theorem berk_step {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) :
    berk (matList A) = toeplitz (bList A) (berk (matList (tailM A))) := by
  unfold berk
  rw [matList_head_tail]
  simp only [List.length_cons,List.length_ofFn,berkCore]
  rw [List.drop_succ_cons,List.drop_zero,listTail_eq,listFirst_eq]
  simp only [bList,matList,List.length_ofFn,get]
  rfl
#print axioms bordered_reindex
#print axioms bList_get
#print axioms berk_step

open D6GammaBerkMath
theorem bList_length {n : Nat} (A : Matrix (Fin (n+1)) (Fin (n+1)) BerkRing) :
    (bList A).length=n+2 := by simp [bList,moment_length]
theorem charpoly_top {n : Nat} (A : Matrix (Fin n) (Fin n) BerkRing) :
    A.charpoly.coeff n=1 := by
  have H := A.charpoly_monic
  rw [Polynomial.Monic.def,Polynomial.leadingCoeff,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] at H
  exact H
theorem actual_berk_get {n : Nat} (A : Matrix (Fin n) (Fin n) BerkRing) (k : Nat) :
    get (berk (matList A)) k=revCoeff A.charpoly n k := by
  induction n generalizing k with
  | zero =>
    have H : matList A=[] := rfl
    cases k with
    | zero => simp [H,berk,berkCore,get,revCoeff,Matrix.charpoly_isEmpty]
    | succ k => simp [H,berk,berkCore,get,revCoeff]
  | succ n ih =>
    by_cases hk : k≤n+1
    · cases k with
      | zero => rw [berk_monic]; simp [revCoeff,charpoly_top]
      | succ k =>
        let e := n-k
        have hkn : k≤n := by omega
        have he : e≤n := Nat.sub_le _ _
        have eq0 : n+1-(k+1)=e := by dsimp [e]; omega
        have eq1 : n-e+2=k+1+1 := by dsimp [e]; omega
        have eq2 : n-e+1=k+1 := by dsimp [e]; omega
        have H := charBerkToep (tailM A) (vMat A) (wMat A) (dMat A) e
            (by rwa [Fintype.card_fin])
        rw [Fintype.card_fin,bordered_reindex,eq1,eq2] at H
        rw [revCoeff,if_pos hk,eq0,H,berk_step,toeplitz_get]
        · apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_range.mp hj
          rw [ih,bList_get _ _ (by omega)]
        · rw [bList_length]; omega
    · rw [revCoeff,if_neg hk,get_zero_out]
      rw [berk_length]; simp [matList]; omega
#print axioms actual_berk_get


open Matrix

#print axioms actual_berk_get
end D6GammaRingBerk
