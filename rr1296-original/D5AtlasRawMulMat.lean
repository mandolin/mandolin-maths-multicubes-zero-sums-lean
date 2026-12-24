import D5AtlasRawEDeltaDirection
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace D5AtlasRawMulMat
open Matrix D5PhasePolynomial D5AtlasRawDeltaSplit D5AtlasRawPhysicalTorus
open D5AtlasRawBoundaryDim QuadraticAlgebra
variable {K:Type}[Field K]
/-- The actual multiplication matrix M_delta in the original
    basis (1,T,T²,J,JT,JT²), J²=-A, T³=d.
    All columns are the physical left products by delta. -/
def mulMat {R:Type*}[CommRing R](d A:R)(x:Fin 6→R):Matrix (Fin 6) (Fin 6) R:=
  Matrix.of ![![x 0,d*x 2,d*x 1,-A*x 3,-A*d*x 5,-A*d*x 4],
     ![x 1,x 0,d*x 2,-A*x 4,-A*x 3,-A*d*x 5],
     ![x 2,x 1,x 0,-A*x 5,-A*x 4,-A*x 3],
     ![x 3,d*x 5,d*x 4,x 0,d*x 2,d*x 1],
     ![x 4,x 3,d*x 5,x 1,x 0,d*x 2],
     ![x 5,x 4,x 3,x 2,x 1,x 0]]
theorem mulMat_map {R S:Type*}[CommRing R][CommRing S](φ:R→+*S)(d A:R)(x:Fin 6→R):
    (mulMat d A x).map φ=mulMat (φ d) (φ A) (fun i=>φ (x i)):=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mulMat]
def coords (A:K)(x:Tri A):Fin 6→K:=
  ![(x 0).re,(x 1).re,(x 2).re,(x 0).im,(x 1).im,(x 2).im]
theorem input_coords (A:K)(x:Tri A):inputTri A (coords A x)=x:=by
  funext i
  fin_cases i <;> ext <;> rfl
theorem mulMat_vec (d A:K)(x y:Fin 6→K):
    mulMat d A x *ᵥ y=coords A (triMul d A (inputTri A x) (inputTri A y)):=by
  funext i
  fin_cases i <;> simp [mulMat,coords,triMul,inputTri,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,re_add,im_add,re_mul,im_mul] <;> ring
/-- The true six-evaluation matrix of the same physical basis. -/
def evMat (j r s t:K):Matrix (Fin 6) (Fin 6) K:=
  Matrix.of ![![1,r,r^2,j,j*r,j*r^2],
     ![1,s,s^2,j,j*s,j*s^2],
     ![1,t,t^2,j,j*t,j*t^2],
     ![1,r,r^2,-j,-j*r,-j*r^2],
     ![1,s,s^2,-j,-j*s,-j*s^2],
     ![1,t,t^2,-j,-j*t,-j*t^2]]
theorem evMat_vec (A j r s t:K)(x:Fin 6→K):
    evMat j r s t *ᵥ x=tuple (evalThree A j r s t (inputTri A x)) (evalThree A (-j) r s t (inputTri A x)):=by
  funext i
  fin_cases i <;> simp [evMat,tuple,evalThree,evalTri,qEval,inputTri,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
theorem tuple_mul (a b c d:Fin 3→K):
    tuple (fun i=>a i*c i) (fun i=>b i*d i)=fun i=>tuple a b i*tuple c d i:=by
  funext i;fin_cases i <;> rfl
theorem split_matrix (d A j r s t:K)(hr:r^3=d)(hs:s^3=d)(ht:t^3=d)(hj:j^2= -A)(x:Fin 6→K):
    evMat j r s t * mulMat d A x=
      Matrix.diagonal (tuple (evalThree A j r s t (inputTri A x)) (evalThree A (-j) r s t (inputTri A x))) * evMat j r s t:=by
  apply Matrix.mulVec_injective
  funext y
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,mulMat_vec,evMat_vec, input_coords,
    evMat_vec]
  have hj':(-j)^2= -A:=by rw [neg_sq,hj]
  have Ep:evalThree A j r s t (triMul d A (inputTri A x) (inputTri A y))=
      fun i=>evalThree A j r s t (inputTri A x) i*evalThree A j r s t (inputTri A y) i:=by
    funext i
    fin_cases i
    · exact eval_mul d A r j hr hj _ _
    · exact eval_mul d A s j hs hj _ _
    · exact eval_mul d A t j ht hj _ _
  have Em:evalThree A (-j) r s t (triMul d A (inputTri A x) (inputTri A y))=
      fun i=>evalThree A (-j) r s t (inputTri A x) i*evalThree A (-j) r s t (inputTri A y) i:=by
    funext i
    fin_cases i
    · exact eval_mul d A r (-j) hr hj' _ _
    · exact eval_mul d A s (-j) hs hj' _ _
    · exact eval_mul d A t (-j) ht hj' _ _
  rw [Ep,Em,tuple_mul]
  funext i
  rw [Matrix.mulVec_diagonal]
theorem evMat_det (A j r s t:K)(hj:j≠0)(h2:(2:K)≠0)(h1:s-r≠0)(htr:t-r≠0)(h3:t-s≠0):
    (evMat j r s t).det≠0:=by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  let u:Fin 3→K:=![y 0,y 1,y 2]
  let v:Fin 3→K:=![y 3,y 4,y 5]
  obtain ⟨x,hx,hy⟩:=D5AtlasRawVandermonde.six_coordinates A j r s t hj h2 h1 htr h3 u v
  change evalThree A j r s t (inputTri A x)=u at hx
  change evalThree A (-j) r s t (inputTri A x)=v at hy
  refine ⟨x,?_⟩
  rw [evMat_vec A,hx,hy]
  funext i;fin_cases i <;> rfl
/-- Vanishing of all physical five-minors forces the adjugate
    of the diagonal split matrix to vanish via the actual S M=D S. -/
theorem adjugate_split_zero (d A j r s t:K)(hr:r^3=d)(hs:s^3=d)(ht:t^3=d)(hj:j^2= -A)
    (hj0:j≠0)(h2:(2:K)≠0)(h1:s-r≠0)(htr:t-r≠0)(h3:t-s≠0)(x:Fin 6→K)
    (hM:∀ i j:Fin 6,((mulMat d A x).submatrix i.succAbove j.succAbove).det=0):
    Matrix.adjugate (Matrix.diagonal (tuple (evalThree A j r s t (inputTri A x))
      (evalThree A (-j) r s t (inputTri A x))))=0:=by
  let B:=mulMat d A x
  let S:=evMat j r s t
  let D:=Matrix.diagonal (tuple (evalThree A j r s t (inputTri A x)) (evalThree A (-j) r s t (inputTri A x)))
  have H:=split_matrix d A j r s t hr hs ht hj x
  change S*B=D*S at H
  have Hadj:B.adjugate=0:=by
    ext i j
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix,hM,mul_zero]
    rfl
  have HA:=congrArg Matrix.adjugate H
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,Hadj,zero_mul] at HA
  have H0:=congrArg (fun V:Matrix (Fin 6) (Fin 6) K=>S*V) HA
  rw [mul_zero,←Matrix.mul_assoc,Matrix.mul_adjugate] at H0
  have H1:S.det≠0:=evMat_det A j r s t hj0 h2 h1 htr h3
  ext i j
  have E:=congrArg (fun V:Matrix (Fin 6) (Fin 6) K=>V i j) H0.symm
  have E':S.det*D.adjugate i j=0:=by
    simpa [Matrix.smul_mul,Matrix.one_mul,Matrix.smul_apply] using E
  exact (mul_eq_zero.mp E').resolve_left H1
#print axioms mulMat_map
#print axioms input_coords
#print axioms mulMat_vec
#print axioms evMat_vec
#print axioms split_matrix
#print axioms evMat_det
#print axioms adjugate_split_zero
end D5AtlasRawMulMat



