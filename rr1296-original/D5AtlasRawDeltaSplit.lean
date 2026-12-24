import D5PhasePolynomial
import D5AtlasRawDeltaTorus
namespace D5AtlasRawDeltaSplit
open QuadraticAlgebra D5PhasePolynomial D5SixNormBridge D5NormDivisibility
variable {K:Type*}[Field K]
def qEval (A j:K)(q:Q A):K:=q.re+j*q.im
def evalTri (A r j:K)(x:Tri A):K:=qEval A j (x 0)+r*qEval A j (x 1)+r^2*qEval A j (x 2)
theorem qEval_mul (A j:K)(hj:j^2= -A)(q v:Q A):qEval A j (q*v)=qEval A j q*qEval A j v:=by
  simp [qEval,re_mul,im_mul]
  linear_combination -q.im*v.im*hj
theorem qEval_add (A j:K)(q v:Q A):qEval A j (q+v)=qEval A j q+qEval A j v:=by simp [qEval];ring
theorem qEval_sub (A j:K)(q v:Q A):qEval A j (q-v)=qEval A j q-qEval A j v:=by simp [qEval];ring
theorem qEval_C (A j v:K):qEval A j (QuadraticAlgebra.C v)=v:=by simp [qEval]
theorem qEval_algMap (A j v:K):qEval A j (algebraMap K (Q A) v)=v:=qEval_C A j v
theorem qEval_pow (A j:K)(hj:j^2= -A)(q:Q A)(n:ℕ):qEval A j (q^n)=(qEval A j q)^n:=by
  induction n with
  | zero=>simp [qEval]
  | succ n ih=>rw [pow_succ,qEval_mul _ _ hj,ih,pow_succ]
theorem qEval_star (A j:K)(q:Q A):qEval A j (star q)=qEval A (-j) q:=by simp [qEval,re_star,im_star] <;> ring
theorem eval_mul (d A r j:K)(hr:r^3=d)(hj:j^2= -A)(x y:Tri A):
    evalTri A r j (triMul d A x y)=evalTri A r j x*evalTri A r j y:=by
  simp [evalTri,triMul,qEval_add,qEval_mul _ _ hj,qEval_C,qEval_algMap]
  linear_combination -(qEval A j (x 1)*qEval A j (y 2)+qEval A j (x 2)*qEval A j (y 1)+r*qEval A j (x 2)*qEval A j (y 2))*hr
theorem eval_star (A r j:K)(x:Tri A):evalTri A r j (triStar A x)=evalTri A r (-j) x:=by
  simp only [evalTri,triStar,qEval_star]
theorem eval_scale (A r j:K)(hj:j^2= -A)(q:Q A)(x:Tri A):evalTri A r j (triScale A q x)=qEval A j q*evalTri A r j x:=by
  simp [evalTri,triScale,qEval_mul _ _ hj];ring

/-- Exact scalar adjugate evaluation: other two roots are not
    replaced by abstract independent coordinates. -/
theorem other_product (d r s t a b c:K)(hst:s+t= -r)(hp:s*t=r^2)(hr:r^3=d):
   (a+b*s+c*s^2)*(a+b*t+c*t^2)=
   a^2-d*b*c+r*(d*c^2-a*b)+r^2*(b^2-a*c):=by
  calc
    _=a^2+a*b*(s+t)+a*c*((s+t)^2-2*(s*t))+b^2*(s*t)+b*c*(s*t)*(s+t)+c^2*(s*t)^2:=by ring
    _=_:=by rw [hst,hp,←hr];ring
theorem eval_adj (d A r s t j:K)(hst:s+t= -r)(hp:s*t=r^2)(hr:r^3=d)
    (hj:j^2= -A)(x:Tri A):
    evalTri A r j (triAdj d A x)=evalTri A s j x*evalTri A t j x:=by
  have H:=other_product d r s t (qEval A j (x 0)) (qEval A j (x 1)) (qEval A j (x 2)) hst hp hr
  simp [evalTri,triAdj,qEval_mul _ _ hj,qEval_sub,qEval_pow _ _ hj,qEval_C,qEval_algMap]
  linear_combination -H
/-- Actual physical wPoly evaluates to the claimed three-factor
    monomial at each branch/root, with original fixed constant. -/
theorem actual_w_split (d A r s t j:K)(hst:s+t= -r)(hp:s*t=r^2)(hr:r^3=d)
    (hj:j^2= -A)(w:Tri A)(eta:Q A)(x:Fin 6→K):
    evalTri A r j (wPoly d A w eta x)=
      qEval A (-j) eta*evalTri A r j w*evalTri A r j (inputTri A x)*
        evalTri A s (-j) (inputTri A x)*evalTri A t (-j) (inputTri A x):=by
  unfold wPoly
  rw [eval_scale A r j hj,eval_mul d A r j hr hj,eval_mul d A r j hr hj,
    eval_adj d A r s t j hst hp hr hj,eval_star,eval_star,qEval_star]
  ring
#print axioms actual_w_split
#print axioms eval_adj
end D5AtlasRawDeltaSplit

