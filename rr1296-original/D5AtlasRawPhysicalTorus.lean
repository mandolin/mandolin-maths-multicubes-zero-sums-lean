import D5AtlasRawVandermonde
namespace D5AtlasRawPhysicalTorus
open QuadraticAlgebra D5PhasePolynomial D5AtlasRawDeltaSplit D5AtlasRawDeltaSplitNorm
open D5AtlasRawVandermonde D5AtlasRawDeltaTorus D5SixNormBridge
variable {K:Type*}[Field K]
def evalThree (A j r s t:K)(w:Tri A):Fin 3→K:=![evalTri A r j w,evalTri A s j w,evalTri A t j w]
/-- Binding all the physical six split coordinates on one original
    input to the exact previously checked torus. -/
theorem physical_monomials (d A j r s t:K)(hsum:r+s+t=0)(hpair:r*s+r*t+s*t=0)
    (hr:r^3=d)(hs:s^3=d)(ht:t^3=d)(hj:j^2= -A)
    (w:Tri A)(eta:Q A)(x:Fin 6→K):
    let u:=evalThree A j r s t (inputTri A x)
    let v:=evalThree A (-j) r s t (inputTri A x)
    let W:=wPoly d A w eta x
    let L:=lambdaPoly d A eta x
    QuadraticAlgebra.norm L=QuadraticAlgebra.norm eta*M u v∧
    (∀ i,evalThree A j r s t W i=qEval A (-j) eta*evalThree A j r s t w i*Wp u v i)∧
    (∀ i,evalThree A (-j) r s t W i=qEval A j eta*evalThree A (-j) r s t w i*Wm u v i):=by
  have hst:s+t= -r:=by linear_combination hsum
  have hrt:r+t= -s:=by linear_combination hsum
  have hrs:r+s= -t:=by linear_combination hsum
  have p1:s*t=r^2:=by linear_combination hpair-r*hsum
  have p2:r*t=s^2:=by linear_combination hpair-s*hsum
  have p3:r*s=t^2:=by linear_combination hpair-t*hsum
  have hj':(-j)^2= -A:=by rw [neg_sq,hj]
  let u:=evalThree A j r s t (inputTri A x)
  let v:=evalThree A (-j) r s t (inputTri A x)
  let W:=wPoly d A w eta x
  let L:=lambdaPoly d A eta x
  have E1:=actual_lambda_split d A r s t j hst p1 hr hj eta x
  have E2:=actual_lambda_split d A r s t (-j) hst p1 hr hj' eta x
  simp only [neg_neg] at E2
  refine ⟨?_,?_,?_⟩
  · rw [←qEval_pair A j hj L,←qEval_pair A j hj eta]
    change qEval A j L*qEval A (-j) L=_ 
    rw [show qEval A j L=_ from E1,show qEval A (-j) L=_ from E2]
    simp [M,u,v,evalThree]
    ring
  · intro i
    fin_cases i
    · simp [evalThree,Wp,u,v,W];rw [actual_w_split d A r s t j hst p1 hr hj];ring
    · simp [evalThree,Wp,u,v,W];rw [actual_w_split d A s r t j hrt p2 hs hj];ring
    · simp [evalThree,Wp,u,v,W];rw [actual_w_split d A t r s j hrs p3 ht hj];ring
  · intro i
    fin_cases i
    · simp [evalThree,Wm,u,v,W];rw [actual_w_split d A r s t (-j) hst p1 hr hj',neg_neg];ring
    · simp [evalThree,Wm,u,v,W];rw [actual_w_split d A s r t (-j) hrt p2 hs hj',neg_neg];ring
    · simp [evalThree,Wm,u,v,W];rw [actual_w_split d A t r s (-j) hrs p3 ht hj',neg_neg];ring
#print axioms physical_monomials
end D5AtlasRawPhysicalTorus

