import D5AtlasRawDeltaSplit
namespace D5AtlasRawDeltaSplitNorm
open QuadraticAlgebra D5PhasePolynomial D5AtlasRawDeltaSplit D5NormDivisibility D5SixNormBridge
variable {K:Type*}[Field K]
theorem norm_product (d r s t a b c:K)(hst:s+t= -r)(hp:s*t=r^2)(hr:r^3=d):
    (a+r*b+r^2*c)*(a+s*b+s^2*c)*(a+t*b+t^2*c)=a^3+d*b^3+d^2*c^3-3*d*a*b*c:=by
  rw [mul_assoc]
  have H:(a+s*b+s^2*c)*(a+t*b+t^2*c)=a^2-d*b*c+r*(d*c^2-a*b)+r^2*(b^2-a*c):=by
    have E:=other_product d r s t a b c hst hp hr
    convert E using 1 <;> ring
  rw [H]
  linear_combination (b^3+d*c^3-2*a*b*c+r*(b^2*c-a*c^2))*hr

theorem qEval_norm (d A r s t j:K)(hst:s+t= -r)(hp:s*t=r^2)(hr:r^3=d)(hj:j^2= -A)(x:Tri A):
    qEval A j (triNorm d A x)=evalTri A r j x*evalTri A s j x*evalTri A t j x:=by
  have H:=norm_product d r s t (qEval A j (x 0)) (qEval A j (x 1)) (qEval A j (x 2)) hst hp hr
  unfold triNorm N
  have h3:qEval A j (3:Q A)=3:=by simp [qEval]
  simp only [qEval_add,qEval_sub,qEval_mul _ _ hj,qEval_pow _ _ hj,qEval_C,h3,evalTri]
  exact H.symm

theorem actual_lambda_split (d A r s t j:K)(hst:s+t= -r)(hp:s*t=r^2)(hr:r^3=d)(hj:j^2= -A)(eta:Q A)(x:Fin 6→K):
    qEval A j (lambdaPoly d A eta x)=
      qEval A (-j) eta*evalTri A r (-j) (inputTri A x)*
        evalTri A s (-j) (inputTri A x)*evalTri A t (-j) (inputTri A x):=by
  have hj':(-j)^2= -A:=by rw [neg_sq,hj]
  rw [lambdaPoly,qEval_star,qEval_mul _ _ hj',qEval_norm d A r s t (-j) hst hp hr hj']
  ring

theorem qEval_pair (A j:K)(hj:j^2= -A)(q:Q A):
    qEval A j q*qEval A (-j) q=QuadraticAlgebra.norm q:=by
  rw [QuadraticAlgebra.norm_def]
  unfold qEval
  linear_combination -q.im^2*hj
#print axioms actual_lambda_split
#print axioms qEval_pair
end D5AtlasRawDeltaSplitNorm

