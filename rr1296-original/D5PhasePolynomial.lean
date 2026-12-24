import D5ActualGuard
namespace D5PhasePolynomial
open Polynomial QuadraticAlgebra D5NormCoeffExact D5SixNormBridge D5SixNormLaws
open D5NormDivisibility D5CubicAdjActual D5QuadraticCubicNorm
variable {K:Type*}[Field K]

abbrev Tri (A:K):=Fin 3→Q A
noncomputable def liftTri (d A:K)(x:Tri A):QB d A:=
  AdjoinRoot.mk (cubicP (QuadraticAlgebra.C d:Q A)) (quad (x 0) (x 1) (x 2))

def triMul (d A:K)(x y:Tri A):Tri A:=
  let D:Q A:=QuadraticAlgebra.C d
  ![x 0*y 0+D*(x 1*y 2+x 2*y 1),x 0*y 1+x 1*y 0+D*x 2*y 2,x 0*y 2+x 1*y 1+x 2*y 0]
def triAdj (d A:K)(x:Tri A):Tri A:=
  let D:Q A:=QuadraticAlgebra.C d
  ![(x 0)^2-D*x 1*x 2,D*(x 2)^2-x 0*x 1,(x 1)^2-x 0*x 2]
def triStar (A:K)(x:Tri A):Tri A:=fun i=>star (x i)
def triNorm (d A:K)(x:Tri A):Q A:=N (QuadraticAlgebra.C d) (x 0) (x 1) (x 2)
def triScale (A:K)(q:Q A)(x:Tri A):Tri A:=fun i=>q*x i
def inputTri (A:K)(x:Fin 6→K):Tri A:=![⟨x 0,x 3⟩,⟨x 1,x 4⟩,⟨x 2,x 5⟩]

theorem lift_mul (d A:K)(x y:Tri A):
    liftTri d A (triMul d A x y)=liftTri d A x*liftTri d A y:=by
  rw [liftTri,liftTri,liftTri,quad_mul]
  rfl

theorem lift_adj (d A:K)(x:Tri A):
    liftTri d A x*liftTri d A (triAdj d A x)=AdjoinRoot.of _ (triNorm d A x):=by
  exact quad_adj (QuadraticAlgebra.C d:Q A) (x 0) (x 1) (x 2)

theorem lift_scale (d A:K)(q:Q A)(x:Tri A):
    liftTri d A (triScale A q x)=AdjoinRoot.of _ q*liftTri d A x:=by
  rw [liftTri,liftTri]
  change AdjoinRoot.mk _ (quad (q*x 0) (q*x 1) (q*x 2))=
       AdjoinRoot.mk _ (Polynomial.C q)*AdjoinRoot.mk _ (quad (x 0) (x 1) (x 2))
  rw [←map_mul]
  congr 1
  simp only [quad,map_mul]
  ring

theorem phi_input (d A:K)(x:Fin 6→K):
    phi d A (D5ActualGuard.mkSix d A x)=liftTri d A (inputTri A x):=by
  rw [D5ActualGuard.mkSix,phi_quad]
  rfl

theorem phi_star_input (d A:K)(x:Fin 6→K):
    phi d A (star (D5ActualGuard.mkSix d A x))=liftTri d A (triStar A (inputTri A x)):=by
  have H:star (D5ActualGuard.mkSix d A x)=
      ⟨AdjoinRoot.mk (cubicP d) (quad (x 0) (x 1) (x 2)),
        AdjoinRoot.mk (cubicP d) (quad (-x 3) (-x 4) (-x 5))⟩:=by
    unfold D5ActualGuard.mkSix
    ext
    · simp
    · simp only [im_star,zero_mul,zero_sub]
      rw [←map_neg]
      congr 1
      simp only [quad,map_neg]
      ring
  rw [H,phi_quad]
  unfold liftTri triStar inputTri
  congr 1
  congr 1 <;> simp [QuadraticAlgebra.star_mk]

theorem phase_norm (d A:K)(x:Fin 6→K):
    sixNorm d A (D5ActualGuard.mkSix d A x)=triNorm d A (inputTri A x):=by
  rw [D5ActualGuard.mkSix,sixNorm_quad]
  rfl

/-- Actual adjugate polynomial w0 = bar eta * wstar * δ * Adj(bar δ).
    lambda0 = bar(eta*Nδ).  No division on input coordinates. -/
def lambdaPoly (d A:K)(eta:Q A)(x:Fin 6→K):Q A:=
  star (eta*triNorm d A (inputTri A x))

def wPoly (d A:K)(wstar:Tri A)(eta:Q A)(x:Fin 6→K):Tri A:=
  triScale A (star eta)
    (triMul d A (triMul d A wstar (inputTri A x)) (triAdj d A (triStar A (inputTri A x))))

theorem actual_wPoly_cross (d A:K)(wstar:Six d A)(w:Tri A)
    (hw:phi d A wstar=liftTri d A w)(eta:Q A)(x:Fin 6→K):
    liftTri d A (wPoly d A w eta x)*phi d A (star (D5ActualGuard.mkSix d A x))=
      phi d A (scalar d A (lambdaPoly d A eta x)*wstar*D5ActualGuard.mkSix d A x):=by
  rw [wPoly,lift_scale,lift_mul,lift_mul,phi_star_input]
  simp only [map_mul,phi_scalar,hw,phi_input]
  have HA:=lift_adj d A (triStar A (inputTri A x))
  have HN:triNorm d A (triStar A (inputTri A x))=star (triNorm d A (inputTri A x)):=by
    unfold triNorm triStar
    exact (D5ActualEtaNorm.star_N (-A) d (inputTri A x 0) (inputTri A x 1) (inputTri A x 2)).symm
  rw [HN] at HA
  unfold lambdaPoly
  rw [star_mul,map_mul]
  calc
    _ = (AdjoinRoot.of _ (star eta)*liftTri d A w*liftTri d A (inputTri A x))*
          (liftTri d A (triStar A (inputTri A x))*liftTri d A (triAdj d A (triStar A (inputTri A x)))):=by ac_rfl
    _ = _ := by rw [HA]; ac_rfl

#print axioms actual_wPoly_cross
#print axioms phase_norm
end D5PhasePolynomial
