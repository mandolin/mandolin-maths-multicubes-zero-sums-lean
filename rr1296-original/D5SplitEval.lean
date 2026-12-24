import D5SplitPhase
namespace D5SplitEval
open QuadraticAlgebra D5NormDivisibility D5QuadraticCubicNorm
variable {K:Type*}[Field K]

/-- Actual evaluation at a split quadratic root. -/
def ev (U V j:K)(hj:j^2= -U*V):QuadraticAlgebra K (-U*V) 0→+*K where
  toFun q:=q.re+j*q.im
  map_one':=by simp
  map_zero':=by simp
  map_add' x y:=by simp [re_add,im_add];ring
  map_mul' x y:=by
    simp only [re_mul,im_mul,zero_mul,add_zero]
    linear_combination -x.im*y.im*hj

theorem ev_C (U V j:K)(hj:j^2= -U*V)(x:K):
    ev U V j hj (QuadraticAlgebra.C x)=x:=by simp [ev]

/-- Two split evaluations distinguish the actual original coefficients. -/
theorem two_evals_injective (U V j:K)(hj:j^2= -U*V)(h2:(2:K)≠0)(hj0:j≠0)
    (A B:QuadraticAlgebra K (-U*V) 0)
    (hp:ev U V j hj A=ev U V j hj B)
    (hm:ev U V (-j) (by rw [neg_sq,hj]) A=ev U V (-j) (by rw [neg_sq,hj]) B):A=B:=by
  change A.re+j*A.im=B.re+j*B.im at hp
  change A.re+(-j)*A.im=B.re+(-j)*B.im at hm
  ext
  · apply mul_left_cancel₀ h2
    linear_combination hp+hm
  · apply mul_left_cancel₀ (mul_ne_zero h2 hj0)
    linear_combination hp-hm

/-- Physical coefficient recovery from any two prescribed split values. -/
theorem split_read (V j x y:K)(hV:V≠0)(h2:(2:K)≠0)(hj:j≠0):
    V*((x+y)/(2*V))+j*((x-y)/(2*j))=x ∧
    V*((x+y)/(2*V))-j*((x-y)/(2*j))=y:=by
  constructor <;> field_simp <;> ring

#print axioms ev_C
#print axioms two_evals_injective
#print axioms split_read
end D5SplitEval
