import D5PhasePolynomial
namespace D5PhaseBaseChange
open QuadraticAlgebra D5SixNormBridge D5PhasePolynomial D5NormDivisibility
variable {K L:Type*}[Field K][Field L]

def Qmap (f:K→+*L)(A:K):Q A→+*Q (f A) where
  toFun q:=⟨f q.re,f q.im⟩
  map_zero':=by ext <;> simp
  map_one':=by ext <;> simp
  map_add' a b:=by ext <;> simp [re_add,im_add,map_add]
  map_mul' a b:=by ext <;> simp [re_mul,im_mul,map_add,map_mul,map_neg]

theorem Qmap_star (f:K→+*L)(A:K)(q:Q A):
    Qmap f A (star q)=star (Qmap f A q):=by ext <;> simp [Qmap,re_star,im_star,map_neg]
theorem Qmap_C (f:K→+*L)(A a:K):
    Qmap f A (QuadraticAlgebra.C a)=QuadraticAlgebra.C (f a):=by ext <;> simp [Qmap]

def Tmap (f:K→+*L)(A:K)(x:Tri A):Tri (f A):=fun i=>Qmap f A (x i)

theorem Tmap_mul (f:K→+*L)(d A:K)(x y:Tri A):
    Tmap f A (triMul d A x y)=triMul (f d) (f A) (Tmap f A x) (Tmap f A y):=by
  funext i
  fin_cases i
  · change Qmap f A (x 0*y 0+QuadraticAlgebra.C d*(x 1*y 2+x 2*y 1))=_
    simp only [map_mul,map_add,Qmap_C]
    rfl
  · change Qmap f A (x 0*y 1+x 1*y 0+QuadraticAlgebra.C d*x 2*y 2)=_
    simp only [map_mul,map_add,Qmap_C]
    rfl
  · change Qmap f A (x 0*y 2+x 1*y 1+x 2*y 0)=_
    simp only [map_mul,map_add]
    rfl

theorem Tmap_adj (f:K→+*L)(d A:K)(x:Tri A):
    Tmap f A (triAdj d A x)=triAdj (f d) (f A) (Tmap f A x):=by
  funext i
  fin_cases i
  · change Qmap f A ((x 0)^2-QuadraticAlgebra.C d*x 1*x 2)=_
    simp only [map_mul,map_sub,map_pow,Qmap_C]
    rfl
  · change Qmap f A (QuadraticAlgebra.C d*(x 2)^2-x 0*x 1)=_
    simp only [map_mul,map_sub,map_pow,Qmap_C]
    rfl
  · change Qmap f A ((x 1)^2-x 0*x 2)=_
    simp only [map_mul,map_sub,map_pow]
    rfl

theorem Tmap_star (f:K→+*L)(A:K)(x:Tri A):
    Tmap f A (triStar A x)=triStar (f A) (Tmap f A x):=by
  funext i
  exact Qmap_star f A (x i)

theorem Tmap_scale (f:K→+*L)(A:K)(q:Q A)(x:Tri A):
    Tmap f A (triScale A q x)=triScale (f A) (Qmap f A q) (Tmap f A x):=by
  funext i
  exact map_mul _ _ _

theorem Tmap_input (f:K→+*L)(A:K)(x:Fin 6→K):
    Tmap f A (inputTri A x)=inputTri (f A) (fun i=>f (x i)):=by
  funext i
  fin_cases i <;> rfl

theorem Tmap_norm (f:K→+*L)(d A:K)(x:Tri A):
    Qmap f A (triNorm d A x)=triNorm (f d) (f A) (Tmap f A x):=by
  unfold triNorm
  rw [←D5QuadraticCubicNorm.N_map (Qmap f A),Qmap_C]
  rfl

theorem lambda_base_change (f:K→+*L)(d A:K)(eta:Q A)(x:Fin 6→K):
    Qmap f A (lambdaPoly d A eta x)=lambdaPoly (f d) (f A) (Qmap f A eta) (fun i=>f (x i)):=by
  unfold lambdaPoly
  rw [Qmap_star,map_mul,Tmap_norm,Tmap_input]

theorem w_base_change (f:K→+*L)(d A:K)(w:Tri A)(eta:Q A)(x:Fin 6→K):
    Tmap f A (wPoly d A w eta x)=
    wPoly (f d) (f A) (Tmap f A w) (Qmap f A eta) (fun i=>f (x i)):=by
  unfold wPoly
  rw [Tmap_scale,Qmap_star,Tmap_mul,Tmap_mul,Tmap_adj,Tmap_star,Tmap_input]

#print axioms Qmap_star
#print axioms lambda_base_change
#print axioms w_base_change
end D5PhaseBaseChange
