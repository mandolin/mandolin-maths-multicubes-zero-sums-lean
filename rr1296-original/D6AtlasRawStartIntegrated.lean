import Mathlib.LinearAlgebra.Matrix.Adjugate
open Matrix
namespace AtlasSix
variable {R : Type*} [CommRing R]
lemma adjCommReg (A B : Matrix (Fin 6) (Fin 6) R) (h : A*B=B*A) (hr : IsLeftRegular B.det) :
    A.adjugate*B=B*A.adjugate := by
  have h' := congrArg Matrix.adjugate h
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib] at h'
  have H : B.det • (A.adjugate*B) = B.det • (B*A.adjugate) := by
    calc
      B.det • (A.adjugate*B) = (B*B.adjugate)*(A.adjugate*B) := by
        rw [Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul]
      _ = B*(B.adjugate*A.adjugate)*B := by simp only [Matrix.mul_assoc]
      _ = B*(A.adjugate*B.adjugate)*B := by rw [h']
      _ = (B*A.adjugate)*(B.adjugate*B) := by simp only [Matrix.mul_assoc]
      _ = B.det • (B*A.adjugate) := by
        rw [Matrix.adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  ext i j
  exact hr (congrArg (fun M : Matrix (Fin 6) (Fin 6) R => M i j) H)
lemma adjComm (A B : Matrix (Fin 6) (Fin 6) R) (h : A*B=B*A) :
    A.adjugate*B=B*A.adjugate := by
  let f : Matrix (Fin 6) (Fin 6) R →+* Matrix (Fin 6) (Fin 6) (Polynomial R) := Polynomial.C.mapMatrix
  let g : Matrix (Fin 6) (Fin 6) (Polynomial R) →+* Matrix (Fin 6) (Fin 6) R := (Polynomial.evalRingHom 0).mapMatrix
  let B' := f B + (Polynomial.X : (Polynomial R)) • (1 : Matrix (Fin 6) (Fin 6) (Polynomial R))
  have hg : ∀ M, g (f M) = M := by intro M; ext i j; simp [f,g]
  have hB : g B' = B := by ext i j; simp [B',f,g]
  have hAB : f A * B' = B' * f A := by
    simp only [B', mul_add, add_mul, Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,←map_mul,h]
  have hr : IsRegular B'.det := by
    refine Polynomial.Monic.isRegular ?_
    simp only [B',f,Polynomial.Monic.def, ← Polynomial.leadingCoeff_det_X_one_add_C B,add_comm]
    rfl
  have hh := congrArg g (adjCommReg (f A) B' hAB hr.left)
  simp only [map_mul,g,RingHom.map_adjugate] at hh
  change (g (f A)).adjugate * g B' = g B' * (g (f A)).adjugate at hh
  rw [hg,hB] at hh
  exact hh
def mat (a b c d e f : R) : Matrix (Fin 6) (Fin 6) R :=
  !![a,2*c,2*b,-d,-2*f,-2*e;
     b,a,2*c,-e,-d,-2*f;
     c,b,a,-f,-e,-d;
     d,2*f,2*e,a,2*c,2*b;
     e,d,2*f,b,a,2*c;
     f,e,d,c,b,a]
def cof0 (a b c d e f : R) : R := a*a-d*d-2*(b*c-e*f)
def cofi0 (a b c d e f : R) : R := 2*a*d-2*(b*f+c*e)
def cof1 (a b c d e f : R) : R := 2*(c*c-f*f)-(a*b-d*e)
def cofi1 (a b c d e f : R) : R := 4*c*f-(a*e+b*d)
def cof2 (a b c d e f : R) : R := b*b-e*e-(a*c-d*f)
def cofi2 (a b c d e f : R) : R := 2*b*e-(a*f+c*d)
def w0 (a b c d e f : R) : R := a*cof0 a b c d e f-d*cofi0 a b c d e f+
  2*(b*cof2 a b c d e f-e*cofi2 a b c d e f+c*cof1 a b c d e f-f*cofi1 a b c d e f)
def wi (a b c d e f : R) : R := a*cofi0 a b c d e f+d*cof0 a b c d e f+
  2*(b*cofi2 a b c d e f+e*cof2 a b c d e f+c*cofi1 a b c d e f+f*cof1 a b c d e f)
def bar (a b c d e f : R) : Fin 6 → R :=
  ![cof0 a b c d e f*w0 a b c d e f + cofi0 a b c d e f*wi a b c d e f,
    cof1 a b c d e f*w0 a b c d e f + cofi1 a b c d e f*wi a b c d e f,
    cof2 a b c d e f*w0 a b c d e f + cofi2 a b c d e f*wi a b c d e f,
    cofi0 a b c d e f*w0 a b c d e f - cof0 a b c d e f*wi a b c d e f,
    cofi1 a b c d e f*w0 a b c d e f - cof1 a b c d e f*wi a b c d e f,
    cofi2 a b c d e f*w0 a b c d e f - cof2 a b c d e f*wi a b c d e f]
def norm (a b c d e f : R) : R := w0 a b c d e f ^ 2 + wi a b c d e f ^ 2
def mul (x y : Fin 6 → R) : Fin 6 → R :=
 ![x 0*y 0-x 3*y 3+2*(x 1*y 2-x 4*y 5+x 2*y 1-x 5*y 4),
   x 0*y 1-x 3*y 4+x 1*y 0-x 4*y 3+2*(x 2*y 2-x 5*y 5),
   x 0*y 2-x 3*y 5+x 1*y 1-x 4*y 4+x 2*y 0-x 5*y 3,
   x 0*y 3+x 3*y 0+2*(x 1*y 5+x 4*y 2+x 2*y 4+x 5*y 1),
   x 0*y 4+x 3*y 1+x 1*y 3+x 4*y 0+2*(x 2*y 5+x 5*y 2),
   x 0*y 5+x 3*y 2+x 1*y 4+x 4*y 1+x 2*y 3+x 5*y 0]
def matOf (x : Fin 6 → R) := mat (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
lemma matrix_action (x y : Fin 6 → R) : matOf x *ᵥ y = mul x y := by
  funext k
  fin_cases k <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,matOf,mat,mul] <;> ring
lemma mat_commute (x y : Fin 6 → R) : mul x y = mul y x := by
  funext k
  fin_cases k <;> simp [mul] <;> ring

set_option maxHeartbeats 1000000 in
lemma matOf_comm (x y : Fin 6 → R) : matOf x * matOf y = matOf y * matOf x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,matOf,mat] <;> ring
lemma mat_unit (x : Fin 6 → R) : matOf x *ᵥ ![1,0,0,0,0,0] = x := by
  funext k
  fin_cases k <;> simp [matOf,mat,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
lemma adj_read (x z b : Fin 6 → R) (hb : (matOf x).adjugate *ᵥ ![1,0,0,0,0,0] = b) :
    (matOf x).adjugate *ᵥ z = mul b z := by
  calc
    _ = (matOf x).adjugate *ᵥ (matOf z *ᵥ ![1,0,0,0,0,0]) := by rw [mat_unit]
    _ = ((matOf x).adjugate * matOf z) *ᵥ ![1,0,0,0,0,0] := by rw [Matrix.mulVec_mulVec]
    _ = (matOf z * (matOf x).adjugate) *ᵥ ![1,0,0,0,0,0] := by rw [adjComm _ _ (matOf_comm x z)]
    _ = matOf z *ᵥ b := by rw [← Matrix.mulVec_mulVec,hb]
    _ = mul b z := by rw [matrix_action,mat_commute]
lemma matBar (a b c d e f : R) : mat a b c d e f *ᵥ bar a b c d e f =
    ![norm a b c d e f,0,0,0,0,0] := by
  funext k
  fin_cases k <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,mat,bar,norm,w0,wi,cof0,cofi0,cof1,cofi1,cof2,cofi2] <;> ring
set_option maxHeartbeats 1200000 in
lemma barAll (a b c d e f : R) (i : Fin 6) :
    (mat a b c d e f).adjugate i 0 = bar a b c d e f i := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero]
  fin_cases i <;> simp [Matrix.updateRow_apply,Fin.sum_univ_succ] <;>
    simp [Matrix.det_succ_row_zero,Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,mat,bar,w0,wi,cof0,cofi0,cof1,cofi1,cof2,cofi2] <;> ring
lemma barAdjVec (a b c d e f : R) :
    (mat a b c d e f).adjugate *ᵥ ![1,0,0,0,0,0] = bar a b c d e f := by
  funext i
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using barAll a b c d e f i
lemma detNorm (a b c d e f : R) : (mat a b c d e f).det=norm a b c d e f := by
  have h := Matrix.det_eq_sum_mul_adjugate_row (mat a b c d e f) 0
  simp_rw [barAll] at h
  have h0 := congrFun (matBar a b c d e f) (0:Fin 6)
  change (∑ j : Fin 6, mat a b c d e f 0 j*bar a b c d e f j)=norm a b c d e f at h0
  exact h.trans h0

lemma adj_read_actual (x z : Fin 6 → R) :
    (matOf x).adjugate *ᵥ z = mul (bar (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) z := by
  apply adj_read
  exact barAdjVec _ _ _ _ _ _
#print axioms adj_read_actual
#print axioms detNorm
#print axioms barAdjVec
#print axioms adjComm
#print axioms matOf_comm
#print axioms adj_read
end AtlasSix
open Matrix
namespace AtlasJacobi
variable {R : Type*} [CommRing R]
def unitCol {n : ℕ} (i : Fin n) : Fin n → R := fun t => if t = i then 1 else 0
lemma unit_det {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (i j : Fin (n+1)) :
    Matrix.det (M.updateCol j (unitCol i)) = (-1) ^ (i.val+j.val) * Matrix.det (M.submatrix i.succAbove j.succAbove) := by
  rw [Matrix.det_succ_column _ j]
  rw [Finset.sum_eq_single i]
  · simp [unitCol]
  · intro b hb hbi
    simp [unitCol, hbi]
  · simp
lemma twice (M : Matrix (Fin 6) (Fin 6) R) (j : Fin 6) (i m : Fin 5) :
    Matrix.det ((M.updateCol (j.succAbove i) (unitCol m.succ)).updateCol j (unitCol 0)) =
      (-1) ^ (j.val+m.val+i.val) * Matrix.det (M.submatrix (Fin.succ ∘ m.succAbove) (j.succAbove ∘ i.succAbove)) := by
  rw [unit_det]
  simp only [Fin.val_zero, zero_add, Fin.succAbove_zero]
  have h : (M.updateCol (j.succAbove i) (unitCol m.succ)).submatrix Fin.succ j.succAbove =
      (M.submatrix Fin.succ j.succAbove).updateCol i (unitCol m) := by
    ext a b
    by_cases hb : b = i
    · subst b
      simp [Matrix.submatrix_apply, unitCol]
    · have hb' : j.succAbove b ≠ j.succAbove i := by
        intro h
        exact hb (Fin.succAbove_right_inj.mp h)
      simp [Matrix.submatrix_apply, Matrix.updateCol_ne, hb, hb']
  rw [h, unit_det, Matrix.submatrix_submatrix]
  simp only [pow_add,mul_assoc]
-- Exact production pair i<j (i is the lower physical column):
lemma lowerHigher (M : Matrix (Fin 6) (Fin 6) R) (j : Fin 6) (i m : Fin 5)
    (hij : i.castSucc < j) :
    -(Matrix.det ((M.updateCol i.castSucc (unitCol m.succ)).updateCol j (unitCol 0))) =
      (-1) ^ (i.val+j.val+m.succ.val) *
        Matrix.det (M.submatrix (Fin.succ ∘ m.succAbove) (j.succAbove ∘ i.succAbove)) := by
  rw [← Fin.succAbove_of_castSucc_lt _ _ hij, twice]
  simp only [Fin.val_succ, pow_add, pow_one]
  ring
lemma vectorTwice (M : Matrix (Fin 6) (Fin 6) R) (j : Fin 6) (i : Fin 5) (z : Fin 6 → R) :
    Matrix.det ((M.updateCol (j.succAbove i) z).updateCol j (unitCol 0)) =
      ∑ m : Fin 5, (-1) ^ (j.val+m.val+i.val) * z m.succ *
        Matrix.det (M.submatrix (Fin.succ ∘ m.succAbove) (j.succAbove ∘ i.succAbove)) := by
  rw [unit_det]
  simp only [Fin.val_zero, zero_add, Fin.succAbove_zero]
  have h : (M.updateCol (j.succAbove i) z).submatrix Fin.succ j.succAbove =
      (M.submatrix Fin.succ j.succAbove).updateCol i (z ∘ Fin.succ) := by
    ext a b
    by_cases hb : b = i
    · subst b
      simp [Matrix.submatrix_apply]
    · have hb' : j.succAbove b ≠ j.succAbove i := by
        intro h
        exact hb (Fin.succAbove_right_inj.mp h)
      simp [Matrix.submatrix_apply, Matrix.updateCol_ne, hb, hb']
  rw [h, Matrix.det_succ_column _ i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : ((M.submatrix Fin.succ j.succAbove).updateCol i (z ∘ Fin.succ)).submatrix m.succAbove i.succAbove =
      M.submatrix (Fin.succ ∘ m.succAbove) (j.succAbove ∘ i.succAbove) := by
    ext a b
    simp [Matrix.submatrix_apply, Matrix.updateCol_ne, Fin.succAbove_ne]
  rw [hm', Matrix.updateCol_self]
  simp only [Function.comp_apply, pow_add]
  ring
lemma vectorLowerHigher (M : Matrix (Fin 6) (Fin 6) R) (j : Fin 6) (i : Fin 5) (z : Fin 6 → R)
    (hij : i.castSucc < j) :
    -(Matrix.det ((M.updateCol i.castSucc z).updateCol j (unitCol 0))) =
      ∑ m : Fin 5, (-1) ^ (i.val+j.val+m.succ.val) * z m.succ *
        Matrix.det (M.submatrix (Fin.succ ∘ m.succAbove) (j.succAbove ∘ i.succAbove)) := by
  rw [← Fin.succAbove_of_castSucc_lt _ _ hij, vectorTwice, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Fin.val_succ,pow_add,pow_one]
  ring
lemma vectorHigherLower (M : Matrix (Fin 6) (Fin 6) R) (j : Fin 6) (i : Fin 5) (z : Fin 6 → R)
    (hij : j ≤ i.castSucc) :
    Matrix.det ((M.updateCol i.succ z).updateCol j (unitCol 0)) =
      ∑ m : Fin 5, (-1) ^ (i.succ.val+j.val+m.succ.val) * z m.succ *
        Matrix.det (M.submatrix (Fin.succ ∘ m.succAbove) (j.succAbove ∘ i.succAbove)) := by
  rw [← Fin.succAbove_of_le_castSucc _ _ hij, vectorTwice]
  rw [Fin.succAbove_of_le_castSucc _ _ hij]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Fin.val_succ,pow_add,pow_one]
  ring
def productionJ (M : Matrix (Fin 6) (Fin 6) R) (j : Fin 6) (phi z : Fin 6 → R) : R :=
    ∑ i : Fin 5, ∑ m : Fin 5,
      (if i.castSucc < j then 1 else -1) *
      phi (j.succAbove i) *
      (-1) ^ ((j.succAbove i).val + j.val + m.succ.val) * z m.succ *
      Matrix.det (M.submatrix (Fin.succ ∘ m.succAbove) (j.succAbove ∘ i.succAbove))
lemma productionJ_eq (M : Matrix (Fin 6) (Fin 6) R) (j : Fin 6) (phi z : Fin 6 → R) :
  productionJ M j phi z =
    - ∑ i : Fin 5, phi (j.succAbove i) *
       Matrix.det ((M.updateCol (j.succAbove i) z).updateCol j (unitCol 0)) := by
  unfold productionJ
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [vectorTwice, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h : i.castSucc < j
  · simp only [if_pos h,Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc, Fin.val_succ,pow_add,pow_one]
    ring
  · have h' : j ≤ i.castSucc := le_of_not_gt h
    simp only [if_neg h,Fin.succAbove_of_le_castSucc _ _ h', Fin.val_succ,pow_add,pow_one]
    ring
def kernel (M : Matrix (Fin 6) (Fin 6) R) (z : Fin 6 → R) (i j : Fin 6) : R :=
   if i = j then 0 else Matrix.det ((M.updateCol i z).updateCol j (unitCol 0))
lemma kernel_contract (M : Matrix (Fin 6) (Fin 6) R) (z : Fin 6 → R) (i k : Fin 6) :
   (∑ j : Fin 6, M k j * kernel M z i j) =
     Matrix.det (M.updateCol i z) * unitCol (0:Fin 6) k -
       z k * Matrix.det (M.updateCol i (unitCol 0)) := by
  have h : ∀ j : Fin 6, M k j * kernel M z i j =
    (M.updateCol i z) k j * Matrix.cramer (M.updateCol i z) (unitCol 0) j -
      (if j = i then z k * Matrix.det (M.updateCol i (unitCol 0)) else 0) := by
    intro j
    by_cases hj : i=j
    · subst j
      have he : (M.updateCol i z).updateCol i (unitCol 0) = M.updateCol i (unitCol 0) := by
        ext a b
        by_cases hb : b=i <;> simp [Matrix.updateCol_apply,hb]
      simp [kernel, Matrix.cramer_apply, he]
    · have hji : j ≠ i := Ne.symm hj
      simp [kernel, hj, hji, Matrix.cramer_apply, Matrix.updateCol_ne]
  simp_rw [h, Finset.sum_sub_distrib]
  have hc := congrFun (Matrix.mulVec_cramer (M.updateCol i z) (unitCol 0)) k
  change (∑ j : Fin 6, (M.updateCol i z) k j * Matrix.cramer (M.updateCol i z) (unitCol 0) j) =
    Matrix.det (M.updateCol i z) * unitCol (0:Fin 6) k at hc
  rw [hc]
  simp
lemma prod_kernel (M : Matrix (Fin 6) (Fin 6) R) (phi z : Fin 6 → R) (j : Fin 6) :
    productionJ M j phi z = - ∑ i : Fin 6, phi i * kernel M z i j := by
  rw [productionJ_eq, Fin.sum_univ_succAbove _ j]
  simp [kernel, Fin.succAbove_ne]
lemma global_contract (M : Matrix (Fin 6) (Fin 6) R) (phi z : Fin 6 → R) (k : Fin 6) :
  (∑ j : Fin 6, M k j * productionJ M j phi z) =
     (∑ i : Fin 6, phi i * Matrix.cramer M (unitCol 0) i) * z k -
     (∑ i : Fin 6, phi i * Matrix.cramer M z i) * unitCol (0:Fin 6) k := by
  calc
    _ = - ∑ j : Fin 6, ∑ i : Fin 6, M k j * (phi i * kernel M z i j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [prod_kernel, mul_neg, Finset.mul_sum]
    _ = - ∑ i : Fin 6, ∑ j : Fin 6, M k j * (phi i * kernel M z i j) := by
      rw [Finset.sum_comm]
    _ = ∑ i : Fin 6, (phi i * Matrix.det (M.updateCol i (unitCol 0)) * z k -
             phi i * Matrix.det (M.updateCol i z) * unitCol (0:Fin 6) k) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hr : (∑ j : Fin 6, M k j * (phi i * kernel M z i j)) =
          phi i * ∑ j : Fin 6, M k j * kernel M z i j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hr, kernel_contract]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
      simp_rw [Matrix.cramer_apply]
lemma global_adjugate (M : Matrix (Fin 6) (Fin 6) R) (phi z : Fin 6 → R) :
  M *ᵥ (fun j => productionJ M j phi z) =
    fun k => (∑ i : Fin 6, phi i * (M.adjugate *ᵥ unitCol (0:Fin 6)) i) * z k -
      (∑ i : Fin 6, phi i * (M.adjugate *ᵥ z) i) * unitCol (0:Fin 6) k := by
  funext k
  change (∑ j : Fin 6, M k j * productionJ M j phi z) = _
  rw [global_contract]
  simp_rw [Matrix.cramer_eq_adjugate_mulVec]
#print axioms global_adjugate
#print axioms kernel_contract
#print axioms prod_kernel
#print axioms global_contract
#print axioms productionJ_eq
#print axioms vectorTwice
#print axioms vectorLowerHigher
#print axioms vectorHigherLower
end AtlasJacobi
namespace AtlasSix
variable {R : Type*} [CommRing R]
def actualJ (x phi z : Fin 6 → R) : Fin 6 → R := fun j =>
    AtlasJacobi.productionJ (matOf x) j phi z
lemma actualJacobi (x phi z : Fin 6 → R) :
    mul x (actualJ x phi z) =
      fun k =>
        (∑ i : Fin 6, phi i * bar (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i) * z k -
        (∑ i : Fin 6, phi i * mul (bar (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) z i) *
          AtlasJacobi.unitCol (0:Fin 6) k := by
    have h : AtlasJacobi.unitCol (0:Fin 6) = (![1,0,0,0,0,0] : Fin 6→R) := by
      funext i
      fin_cases i <;> simp [AtlasJacobi.unitCol]
    have hb : (matOf x).adjugate *ᵥ AtlasJacobi.unitCol (0:Fin 6) =
        bar (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      rw [h]
      exact barAdjVec _ _ _ _ _ _
    rw [← matrix_action]
    change matOf x *ᵥ (fun j => AtlasJacobi.productionJ (matOf x) j phi z) = _
    rw [AtlasJacobi.global_adjugate, hb, adj_read_actual]
#print axioms actualJacobi
end AtlasSix
namespace AtlasSix
open BigOperators
variable {R : Type*} [CommRing R]
def one6 : Fin 6 → R := ![1,0,0,0,0,0]
def dot6 (p x : Fin 6 → R) : R := ∑ i, p i*x i
def barOf (x : Fin 6 → R) := bar (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
def rOf (x : Fin 6 → R) := norm (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
def gammaOf (x phi : Fin 6 → R) := dot6 phi (barOf x)
def rhoOf (x phi z : Fin 6 → R) := dot6 phi (mul (barOf x) z)
def dev (A : Fin 16 → Fin 6 → R) (tau : Fin 16 → R) : Fin 6 → R :=
    fun k => ∑ j, tau j * A j k
def mkZ (A : Fin 16 → Fin 6 → R) (tau : Fin 16 → R) (e1 : R) :=
    one6 + e1 • dev A tau
def mkC (x phi z : Fin 6 → R) (l : R) := gammaOf x phi - rhoOf x phi z + rOf x*l
def mkH0 (x phi z : Fin 6 → R) (l c : R) (Ut : Fin 16 → Fin 6 → R) (tau : Fin 16 → R) :=
    c^80 • (actualJ x phi z + l • barOf x) + mul (barOf x) (dev Ut tau)
lemma one_unit : (AtlasJacobi.unitCol (0:Fin 6) : Fin 6 → R) = one6 := by
    funext i
    fin_cases i <;> simp [AtlasJacobi.unitCol,one6]
lemma mul_add_right (x y z : Fin 6 → R) : mul x (y+z) = mul x y+mul x z := by
  simp_rw [←matrix_action,Matrix.mulVec_add]
lemma mul_smul_right (x y : Fin 6 → R) (s : R) : mul x (s • y) = s • mul x y := by
  simp_rw [←matrix_action,Matrix.mulVec_smul]
lemma mul_assoc_actual (x y z : Fin 6 → R) : mul x (mul y z)=mul (mul x y) z := by
  funext k
  fin_cases k <;> simp [mul] <;> ring
lemma mul_one_actual (z : Fin 6 → R) : mul (one6:Fin 6→R) z=z := by
  funext k
  fin_cases k <;> simp [one6,mul]
lemma bar_product (x : Fin 6→R) : mul x (barOf x)=rOf x • one6 := by
  rw [←matrix_action]
  have h := matBar (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  change matOf x *ᵥ barOf x = _ at h
  rw [h]
  funext k
  fin_cases k <;> simp [one6,rOf]
lemma h0_actual (x phi : Fin 6→R) (l e1 : R) (A Ut : Fin 16→Fin 6→R) (tau : Fin 16→R) :
    let z:=mkZ A tau e1
    let c:=mkC x phi z l
    mul x (mkH0 x phi z l c Ut tau) =
      c^81 • one6 + (e1*gammaOf x phi*c^80) • dev A tau + rOf x • dev Ut tau := by
  dsimp only
  let z:=mkZ A tau e1
  let c:=mkC x phi z l
  change mul x (mkH0 x phi z l c Ut tau) =
    c^81 • one6 + (e1*gammaOf x phi*c^80) • dev A tau + rOf x • dev Ut tau
  have hJ : mul x (actualJ x phi z) =
      fun k=>gammaOf x phi * z k-rhoOf x phi z * one6 k := by
    rw [actualJacobi,one_unit]
    rfl
  unfold mkH0
  rw [mul_add_right,mul_smul_right,mul_add_right,mul_smul_right,hJ,bar_product,
    mul_assoc_actual,bar_product]
  rw [mat_commute (rOf x • one6) (dev Ut tau),mul_smul_right,
    mat_commute (dev Ut tau) one6,mul_one_actual]
  funext k
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hz : z k = one6 k+e1*dev A tau k := rfl
  have hc : c=gammaOf x phi-rhoOf x phi z+rOf x*l := rfl
  rw [hz,show c^81=c^80*c by rw [pow_succ]]
  calc
    _ = c^80*((gammaOf x phi-rhoOf x phi z+rOf x*l)*one6 k+
          e1*gammaOf x phi*dev A tau k) + rOf x*dev Ut tau k := by ring
    _ = _ := by rw [←hc]; ring
#print axioms h0_actual
end AtlasSix
open BigOperators
namespace AtlasRaw137
def xIdx (i : Fin 6) : Fin 137 := ⟨i.val, by omega⟩
def phiIdx (i : Fin 6) : Fin 137 := ⟨6+i.val, by omega⟩
def blockIdx (j : Fin 4) (i : Fin 7) : Fin 137 := ⟨12+7*j.val+i.val, by omega⟩
def aIdx (j : Fin 16) (i : Fin 6) : Fin 137 := ⟨40+6*j.val+i.val, by omega⟩
def ellIdx : Fin 137 := 136
def DA : Nat := 12*16*96^4*1000
def DL : Nat := 12*DA
lemma const_den_values : DA=16307453952000 ∧ DL=195689447424000 := by decide
def readX (raw : Fin 137→Int) (i : Fin 6) : ℚ := (raw (xIdx i):ℚ)/12
def readPhi (raw : Fin 137→Int) (i : Fin 6) : ℚ := raw (phiIdx i)
def readBlock (raw : Fin 137→Int) (j : Fin 4) (i : Fin 7) : ℚ := raw (blockIdx j i)
def readA (raw : Fin 137→Int) (j : Fin 16) (i : Fin 6) : ℚ := (raw (aIdx j i):ℚ)/(DA:ℚ)
def readEll (raw : Fin 137→Int) : ℚ := (raw ellIdx:ℚ)/(DL:ℚ)
lemma clear_x (raw : Fin 137→Int) (i : Fin 6) : 12*readX raw i = raw (xIdx i) := by
  unfold readX; ring
lemma clear_a (raw : Fin 137→Int) (j : Fin 16) (i : Fin 6) : (DA:ℚ)*readA raw j i = raw (aIdx j i) := by
  unfold readA DA; norm_num [div_eq_mul_inv]; ring
lemma clear_ell (raw : Fin 137→Int) : (DL:ℚ)*readEll raw = raw ellIdx := by
  unfold readEll DL DA; norm_num [div_eq_mul_inv]; ring
def products (v : List ℚ) : List ℚ :=
  v.foldl (fun P t=>P++P.map (fun p=>p*t)) [1]
lemma productsLen (v : List ℚ) (P : List ℚ) :
    (v.foldl (fun P t=>P++P.map (fun p=>p*t)) P).length=2^v.length*P.length := by
  induction v generalizing P with
  | nil => simp
  | cons t v ih =>
    simp only [List.foldl_cons,ih,List.length_append,List.length_map,List.length_cons,pow_succ]
    ring
def rawTau (raw : Fin 137→Int) (m : Fin 16) : ℚ :=
  (products (List.ofFn fun j : Fin 4 => readBlock raw j 0))[m.val]'(by
    unfold products; rw [productsLen]; simp only [List.length_ofFn,List.length_cons,List.length_nil]; omega)
def rawDev (raw : Fin 137→Int) (i : Fin 6) : ℚ :=
  ∑ j : Fin 16, rawTau raw j * readA raw j i
def rawZ (raw : Fin 137→Int) (e1 : ℚ) (i : Fin 6) : ℚ :=
  (if i=0 then 1 else 0)+e1*rawDev raw i
lemma rawTau0 (raw : Fin 137→Int) : rawTau raw 0=1 := by
  rfl
def rawDelta (raw : Fin 137→Int) (r : ℚ) (j : Fin 4) : ℚ :=
  (readBlock raw j 0)^2+r*readBlock raw j 1
def rawDs (raw : Fin 137→Int) (r : ℚ) (m : Fin 16) : ℚ :=
  (products (List.ofFn (rawDelta raw r)))[m.val]'(by
    unfold products; rw [productsLen]; simp only [List.length_ofFn,List.length_cons,List.length_nil]; omega)
lemma rawDs0 (raw : Fin 137→Int) (r : ℚ) : rawDs raw r 0=1 := by
  rfl
#print axioms rawTau0
#print axioms rawDs0
#print axioms clear_x
#print axioms clear_a
#print axioms clear_ell
#print axioms productsLen
end AtlasRaw137
open BigOperators
namespace AtlasSpectral
variable {K : Type*} [Field K] [CharZero K]
abbrev Pair := K×K
def pmul (r : K) (a b : K×K) : K×K := (a.1*b.1,a.2*b.1+a.1*b.2+r*a.2*b.2)
def tot (r : K) (a : K×K) := a.1+r*a.2
def trace (r c b a : K) : Nat → K×K
  | 0 => (3,0)
  | 1 => (c,0)
  | 2 => (c*c,-2*b)
  | n+3 => (c*(trace r c b a (n+2)).1,
      c*(trace r c b a (n+2)).2-b*tot r (trace r c b a (n+1))+a*tot r (trace r c b a n))
lemma trace_lo (r c b a : K) (n : Nat) (hn : n>0) : (trace r c b a n).1=c^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain _|_|_|n := n
    · omega
    · simp [trace]
    · simp [trace,pow_two]
    · rw [trace,ih _ (by omega) (by omega),pow_succ]
      ring
def tr4 (r : K) (c b a : Fin 4→K) (n : Nat) : K×K :=
  pmul r (pmul r (pmul r (pmul r (1,0) (trace r (c 0) (b 0) (a 0) n))
    (trace r (c 1) (b 1) (a 1) n)) (trace r (c 2) (b 2) (a 2) n)) (trace r (c 3) (b 3) (a 3) n)
lemma tr4_lo (r : K) (c b a : Fin 4→K) (n : Nat) (hn:n>0) :
    (tr4 r c b a n).1=(c 0*c 1*c 2*c 3)^n := by
  simp [tr4,pmul,trace_lo r _ _ _ n hn,mul_pow]
def newton (r : K) (tr : Nat→K×K) (n : Nat) : K×K :=
  if h:n=0 then (1,0) else
    ((∑ j : Fin n, (newton r tr (n-(j.val+1))).1*(tr (j.val+1)).1*(-1:K)^j.val)/(n:K),
     (∑ j : Fin n, (pmul r (newton r tr (n-(j.val+1))) (tr (j.val+1))).2*(-1:K)^j.val)/(n:K))
termination_by n
decreasing_by all_goals omega
lemma newton_lo (r C : K) (tr : Nat→K×K) (htr : ∀ n>0,(tr n).1=C^n) (n : Nat) :
    (newton r tr n).1 = if n=0 then 1 else if n=1 then C else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain _|_|n := n
    · rw [newton]; simp
    · rw [newton]
      norm_num [Fin.sum_univ_one,htr]
      rw [ih 0 (by decide)]
      simp
    · rw [newton]
      simp only [Nat.succ_ne_zero, ↓reduceDIte, ↓reduceIte, Prod.fst]
      have he (j : Fin (n+2)) : (newton r tr (n+2-(j.val+1))).1 =
        if j.val=n+1 then 1 else if j.val=n then C else 0 := by
        rw [ih _ (by omega)]
        have h0 : n+2-(j.val+1)=0 ↔ j.val=n+1 := by omega
        have h1 : n+2-(j.val+1)=1 ↔ j.val=n := by omega
        simp only [h0,h1]
      have htr' (j : Fin (n+2)) := htr (j.val+1) (Nat.succ_pos _)
      simp_rw [he,htr']
      -- split last two slots, whose signs cancel
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
      have hz : (∑ i : Fin n, (if ((i.castSucc).castSucc : Fin (n+2)).val=n+1 then 1 else
        if ((i.castSucc).castSucc : Fin (n+2)).val=n then C else 0) *
           C ^ (((i.castSucc).castSucc : Fin (n+2)).val+1)*(-1:K)^((i.castSucc).castSucc : Fin (n+2)).val)=0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have h0 : i.val≠n+1 := by omega
        have h1 : i.val≠n := by omega
        simp [h0,h1]
      rw [hz]
      simp only [Fin.val_last,Fin.val_castSucc, Nat.add_eq_left, one_ne_zero, false_and, ↓reduceIte, zero_add, add_zero, mul_one, one_mul]
      simp [pow_succ]
      ring_nf
      simp
def actualE (r : K) (c b a : Fin 4→K) (n : Nat) := tot r (newton r (tr4 r c b a) n)
def actualEp (r : K) (c b a : Fin 4→K) (n : Nat) := (newton r (tr4 r c b a) n).2
lemma ep0 (r : K) (c b a : Fin 4→K) : actualEp r c b a 0=0 := by
  rw [actualEp,newton]; simp
lemma ep1 (r : K) (c b a : Fin 4→K) : actualEp r c b a 1=0 := by
  rw [actualEp,newton]; norm_num [Fin.sum_univ_one,tr4,trace,pmul]
  rw [newton]; simp
lemma e0 (r : K) (c b a : Fin 4→K) : actualE r c b a 0=1 := by
  rw [actualE,newton]; simp [tot]
lemma split_high (r : K) (c b a : Fin 4→K) (n : Nat) (h : 2≤n) :
    actualE r c b a n=r*actualEp r c b a n := by
  unfold actualE actualEp tot
  rw [newton_lo r (c 0*c 1*c 2*c 3) _ (tr4_lo r c b a)]
  simp [show n≠0 by omega,show n≠1 by omega]
#print axioms ep0
#print axioms ep1
#print axioms e0
#print axioms split_high
#print axioms trace_lo
#print axioms tr4_lo
#print axioms newton_lo
end AtlasSpectral
open BigOperators
namespace AtlasStartupEval
variable {R : Type*} [CommRing R]
def dev (A : Fin 16→Fin 6→R) (tau : Fin 16→R) : Fin 6→R := fun k=>∑ j, tau j * A j k
def ev (e : Fin 82→R) (c : R) (p : Fin 82→Fin 16→Fin 6→R) : Fin 16→Fin 6→R :=
  fun j k => ∑ t, e t * c^(81-t.val) * p t j k
lemma dev_ev (e : Fin 82→R) (c : R) (p : Fin 82→Fin 16→Fin 6→R) (tau : Fin 16→R) (k : Fin 6) :
    dev (ev e c p) tau k = ∑ t, e t*c^(81-t.val)*dev (p t) tau k := by
  unfold dev ev
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring
def lowStart (e : Fin 82→R) (c : R) (p : Fin 82→Fin 6→R) (k : Fin 6) : R :=
   ∑ t, e t*c^(81-t.val)*p t k
lemma sum82 (f : Fin 82→R) : (∑ i, f i)=f 0+f 1+∑ j : Fin 80,f j.succ.succ := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [add_assoc]
lemma split_eval (e ep : Fin 82→R) (r c : R) (p : Fin 82→Fin 6→R)
    (he : e 0=1) (hep0 : ep 0=0) (hep1 : ep 1=0)
    (hh : ∀ j : Fin 82, 2≤j.val→e j=r*ep j) (k : Fin 6) :
    lowStart e c p k =
      c^81*p 0 k+e 1*c^80*p 1 k+r*lowStart ep c p k := by
  unfold lowStart
  simp only [sum82]
  simp only [Fin.val_zero, Nat.sub_zero, he, hep0, hep1, Fin.val_succ, zero_mul, one_mul, zero_add]
  have H : (∑ i : Fin 80, e i.succ.succ * c ^ (81 - (i.val+1+1)) * p i.succ.succ k)=
      r * ∑ i : Fin 80, ep i.succ.succ * c ^ (81-(i.val+1+1)) * p i.succ.succ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hh _ (by simp [Fin.val_succ])]
    ring
  rw [H]
  rfl
#print axioms dev_ev
#print axioms split_eval
end AtlasStartupEval
open BigOperators
namespace AtlasXorPower
variable {R : Type*} [CommRing R]
def one6 : Fin 6→R := ![1,0,0,0,0,0]
def unitTape : Fin 16→Fin 6→R := fun i=>if i=0 then one6 else 0
def dmul (mul6 : (Fin 6→R)→(Fin 6→R)→(Fin 6→R)) (ds : Nat→R)
    (A B : Fin 16→Fin 6→R) : Fin 16→Fin 6→R :=
  fun m k=>∑ i : Fin 16, ∑ j : Fin 16,
    if i.val ^^^ j.val=m.val then ds (i.val &&& j.val)*mul6 (A i) (B j) k else 0
lemma left_unit (mul6 : (Fin 6→R)→(Fin 6→R)→(Fin 6→R)) (ds : Nat→R)
    (K : Fin 16→Fin 6→R) (h0 : ∀ z,mul6 0 z=0) (h1 : ∀ z,mul6 one6 z=z) (hd : ds 0=1) :
    dmul mul6 ds unitTape K = K := by
  funext m k
  unfold dmul
  rw [Finset.sum_eq_single (0:Fin 16)]
  · simp only [Fin.val_zero,Nat.zero_xor,Nat.zero_and,hd,one_mul,unitTape,↓reduceIte,h1]
    rw [Finset.sum_eq_single m]
    · simp
    · intro j hj hji
      have hv : j.val≠m.val := fun h=>hji (Fin.ext h)
      simp [hv]
    · simp
  · intro i hi hni
    simp [unitTape,hni,h0]
  · simp
def powerTape (mul6 : (Fin 6→R)→(Fin 6→R)→(Fin 6→R)) (ds : Nat→R)
    (K : Fin 16→Fin 6→R) : Nat→Fin 16→Fin 6→R
  | 0 => unitTape
  | n+1 => dmul mul6 ds (powerTape mul6 ds K n) K
lemma power1 (mul6 : (Fin 6→R)→(Fin 6→R)→(Fin 6→R)) (ds : Nat→R)
    (K : Fin 16→Fin 6→R) (h0 : ∀ z,mul6 0 z=0) (h1 : ∀ z,mul6 one6 z=z) (hd : ds 0=1) :
    powerTape mul6 ds K 1=K := by
  rw [powerTape,powerTape,left_unit _ _ _ h0 h1 hd]
def dev (A : Fin 16→Fin 6→R) (tau : Fin 16→R) : Fin 6→R := fun k=>∑ j, tau j*A j k
lemma dev_unit (tau : Fin 16→R) (h : tau 0=1) : dev unitTape tau=one6 := by
  funext k
  unfold dev
  rw [Finset.sum_eq_single (0:Fin 16)]
  · simp [h,unitTape]
  · intro j hj hji
    simp [unitTape,hji]
  · simp
lemma dev_scale (A : Fin 16→Fin 6→R) (tau : Fin 16→R) (gamma : R) :
    dev (gamma • A) tau=gamma • dev A tau := by
  funext k
  simp only [dev,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring
#print axioms left_unit
#print axioms power1
#print axioms dev_unit
#print axioms dev_scale
end AtlasXorPower
namespace AtlasRaw137
def actualFact (raw : Fin 137→Int) (r : ℚ) (j : Fin 4) : ℚ×ℚ×ℚ :=
  let t := readBlock raw j 0
  let n := readBlock raw j 1
  let P := readBlock raw j 2
  let Y := readBlock raw j 3
  let Z := readBlock raw j 4
  let L := readBlock raw j 5
  let N := readBlock raw j 6
  let k : ℚ := if j=3 then 4 else 16
  let dlt:=t^2+r*n
  let a:=L^3+k*N^3
  let b:=3*r*(P*L^2+k*Z*N^2)
  let c:=3*r^2*dlt*(L*P^2+k*N*Z^2)-Y^2*N
  let d1:=r^2*dlt*(P^3+k*Z^3)-Y^2*Z
  (c,dlt*b*d1,a*dlt*r*d1*d1)
def srcE (raw : Fin 137→Int) (r : ℚ) (j : Fin 82) : ℚ :=
  AtlasSpectral.actualE r (fun k=>(actualFact raw r k).1)
    (fun k=>(actualFact raw r k).2.1) (fun k=>(actualFact raw r k).2.2) j.val
def srcEp (raw : Fin 137→Int) (r : ℚ) (j : Fin 82) : ℚ :=
  AtlasSpectral.actualEp r (fun k=>(actualFact raw r k).1)
    (fun k=>(actualFact raw r k).2.1) (fun k=>(actualFact raw r k).2.2) j.val
def srcDs (raw : Fin 137→Int) (r : ℚ) (m : Nat) : ℚ :=
    if h:m<16 then rawDs raw r ⟨m,h⟩ else 0
structure Start where
  x : Fin 6→ℚ
  phi : Fin 6→ℚ
  r : ℚ
  gamma : ℚ
  z : Fin 6→ℚ
  c : ℚ
  tau : Fin 16→ℚ
  U : Fin 16→Fin 6→ℚ
  Ut : Fin 16→Fin 6→ℚ
  H0 : Fin 6→ℚ
def exactStart (raw : Fin 137→Int) : Start :=
  let x := readX raw
  let phi := readPhi raw
  let r := AtlasSix.rOf x
  let gamma := AtlasSix.gammaOf x phi
  let tau := rawTau raw
  let A := readA raw
  let e := srcE raw r
  let ep := srcEp raw r
  let z := AtlasSix.mkZ A tau (e 1)
  let c := AtlasSix.mkC x phi z (readEll raw)
  let p := fun i : Fin 82 => AtlasXorPower.powerTape AtlasSix.mul (srcDs raw r) (gamma • A) i.val
  let U := AtlasStartupEval.ev e c p
  let Ut := AtlasStartupEval.ev ep c p
  let H0 := AtlasSix.mkH0 x phi z (readEll raw) c Ut tau
  ⟨x,phi,r,gamma,z,c,tau,U,Ut,H0⟩
lemma raw_exact_start (raw : Fin 137→Int) :
  AtlasSix.dev (exactStart raw).U (exactStart raw).tau =
    AtlasSix.mul (exactStart raw).x (exactStart raw).H0 := by
  let x := readX raw
  let phi := readPhi raw
  let r := AtlasSix.rOf x
  let gamma := AtlasSix.gammaOf x phi
  let tau := rawTau raw
  let A := readA raw
  let e := srcE raw r
  let ep := srcEp raw r
  let z := AtlasSix.mkZ A tau (e 1)
  let c := AtlasSix.mkC x phi z (readEll raw)
  let p := fun i : Fin 82 => AtlasXorPower.powerTape AtlasSix.mul (srcDs raw r) (gamma • A) i.val
  let U := AtlasStartupEval.ev e c p
  let Ut := AtlasStartupEval.ev ep c p
  let H0 := AtlasSix.mkH0 x phi z (readEll raw) c Ut tau
  change AtlasStartupEval.dev U tau = AtlasSix.mul x H0
  have he : e 0=1 := AtlasSpectral.e0 _ _ _ _
  have he0 : ep 0=0 := AtlasSpectral.ep0 _ _ _ _
  have he1 : ep 1=0 := AtlasSpectral.ep1 _ _ _ _
  have hh (j : Fin 82) (hj : 2≤j.val) : e j=r*ep j := AtlasSpectral.split_high _ _ _ _ _ hj
  have hzero : ∀ z:Fin 6→ℚ, AtlasSix.mul 0 z=0 := by
    intro z; funext k; fin_cases k <;> simp [AtlasSix.mul]
  have hone : ∀ z:Fin 6→ℚ, AtlasSix.mul AtlasXorPower.one6 z=z := AtlasSix.mul_one_actual
  have hds : srcDs raw r 0=1 := by simp [srcDs,rawDs0]
  have hp0 : p 0=AtlasXorPower.unitTape := rfl
  have hp1 : p 1=gamma • A := AtlasXorPower.power1 _ _ _ hzero hone hds
  have hdt0 : AtlasStartupEval.dev (p 0) tau = AtlasSix.one6 := by
    rw [hp0]
    exact AtlasXorPower.dev_unit tau (rawTau0 raw)
  have hdt1 : AtlasStartupEval.dev (p 1) tau = gamma • AtlasSix.dev A tau := by
    rw [hp1]
    exact AtlasXorPower.dev_scale A tau gamma
  funext k
  calc
    _ = AtlasStartupEval.lowStart e c (fun j=>AtlasStartupEval.dev (p j) tau) k :=
      AtlasStartupEval.dev_ev e c p tau k
    _ = c^81*AtlasStartupEval.dev (p 0) tau k+
        e 1*c^80*AtlasStartupEval.dev (p 1) tau k+
        r*AtlasStartupEval.lowStart ep c (fun j=>AtlasStartupEval.dev (p j) tau) k :=
      AtlasStartupEval.split_eval e ep r c _ he he0 he1 hh k
    _ = (AtlasSix.mul x H0) k := by
      rw [hdt0,hdt1]
      unfold AtlasStartupEval.lowStart
      rw [←AtlasStartupEval.dev_ev ep c p tau k]
      have h := congrFun (AtlasSix.h0_actual x phi (readEll raw) (e 1) A Ut tau) k
      change (AtlasSix.mul x H0) k =
        ((c^81 • (AtlasSix.one6 : Fin 6→ℚ) + (e 1*gamma*c^80) • AtlasSix.dev A tau + r • AtlasSix.dev Ut tau) : Fin 6→ℚ) k at h
      rw [h]
      change c^81*AtlasSix.one6 k + e 1*c^80*(gamma*AtlasSix.dev A tau k)+r*AtlasSix.dev Ut tau k = _
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
#print axioms raw_exact_start
end AtlasRaw137

