import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.FDeriv.Mul
import D5NormCoeffExact
namespace D5AtlasRawCubicRatio
open Polynomial D5NormCoeffExact
variable {K:Type*}[Field K]
abbrev V3 (K:Type*):=Fin 3→K
abbrev V6 (K:Type*):=Fin 6→K
def oneV : V3 K:=![1,0,0]
def mulV (d:K)(x y:V3 K):V3 K:=
  ![x 0*y 0+d*(x 1*y 2+x 2*y 1),x 0*y 1+x 1*y 0+d*x 2*y 2,x 0*y 2+x 1*y 1+x 2*y 0]
def adjV (d:K)(x:V3 K):V3 K:=
  ![x 0^2-d*x 1*x 2,d*x 2^2-x 0*x 1,x 1^2-x 0*x 2]
def detV (d:K)(x:V3 K):K:=x 0^3+d*x 1^3+d^2*x 2^3-3*d*x 0*x 1*x 2
def invV (d:K)(x:V3 K):V3 K:=fun i=>adjV d x i / detV d x
theorem mul_assocV (d:K)(a b c:V3 K):mulV d (mulV d a b) c=mulV d a (mulV d b c):=by
  funext i;fin_cases i <;> simp [mulV] <;> ring
theorem mul_commV (d:K)(a b:V3 K):mulV d a b=mulV d b a:=by
  funext i;fin_cases i <;> simp [mulV] <;> ring
theorem one_mulV (d:K)(a:V3 K):mulV d oneV a=a:=by
  funext i;fin_cases i <;> simp [mulV,oneV]
theorem mul_oneV (d:K)(a:V3 K):mulV d a oneV=a:=by rw [mul_commV,one_mulV]
theorem mul_invV (d:K)(a:V3 K)(h:detV d a≠0):mulV d a (invV d a)=oneV:=by
  funext i;fin_cases i <;> simp [mulV,oneV,invV,adjV] <;> field_simp [h] <;> unfold detV <;> ring
def rV (x:V6 K):V3 K:=![x 0,x 1,x 2]
def iV (x:V6 K):V3 K:=![x 3,x 4,x 5]
def normV (d A:K)(x:V6 K):V3 K:=mulV d (rV x) (rV x)+fun i=>A*mulV d (iV x) (iV x) i
def scaleV (d:K)(c:V3 K)(x:V6 K):V6 K:=
  ![mulV d c (rV x) 0,mulV d c (rV x) 1,mulV d c (rV x) 2,
    mulV d c (iV x) 0,mulV d c (iV x) 1,mulV d c (iV x) 2]
theorem scale_oneV (d:K)(x:V6 K):scaleV d oneV x=x:=by
  funext i;fin_cases i <;> simp [scaleV,mulV,oneV,rV,iV]
theorem norm_scaleV (d A:K)(c:V3 K)(x:V6 K):normV d A (scaleV d c x)=mulV d (normV d A x) (mulV d c c):=by
  funext i;fin_cases i <;> simp [normV,scaleV,rV,iV,mulV] <;> ring
/-- The exact cubic quotient ring product, not a reduced-dimensional proxy. -/
theorem mul_coords (d:K)(a b:V3 K):
    AdjoinRoot.mk (cubicP d) (quad (a 0) (a 1) (a 2))*
      AdjoinRoot.mk (cubicP d) (quad (b 0) (b 1) (b 2))=
    AdjoinRoot.mk (cubicP d) (quad (mulV d a b 0) (mulV d a b 1) (mulV d a b 2)):=by
  rw [←map_mul,AdjoinRoot.mk_eq_mk]
  refine ⟨C (a 1*b 2+a 2*b 1)+C (a 2*b 2)*X,?_⟩
  unfold cubicP quad
  simp [mulV,map_add,map_mul] <;> ring
#print axioms mul_assocV
#print axioms mul_invV
#print axioms norm_scaleV
#print axioms mul_coords
end D5AtlasRawCubicRatio


