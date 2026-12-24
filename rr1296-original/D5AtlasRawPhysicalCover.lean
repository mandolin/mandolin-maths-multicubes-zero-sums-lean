import D5AtlasRawPhysicalTorus
import D5AtlasRawDeltaDet
namespace D5AtlasRawPhysicalCover
open QuadraticAlgebra D5PhasePolynomial D5AtlasRawDeltaSplit D5AtlasRawDeltaSplitNorm
open D5AtlasRawPhysicalTorus D5AtlasRawVandermonde D5AtlasRawDeltaTorus D5SixNormBridge
variable {K:Type*}[Field K]
def fixedPlus (A j r s t:K)(w:Tri A)(eta:Q A)(i:Fin 3):K:=
    qEval A (-j) eta*evalThree A j r s t w i
def fixedMinus (A j r s t:K)(w:Tri A)(eta:Q A)(i:Fin 3):K:=
    qEval A j eta*evalThree A (-j) r s t w i

/-- Actual original δ coefficients realize arbitrary nonzero m and
    plus evaluations, with the minus values constrained by the
    original fixed phase constants, exactly. -/
theorem physical_cover (d A j r s t:K)(hsum:r+s+t=0)(hpair:r*s+r*t+s*t=0)
    (hr:r^3=d)(hs:s^3=d)(ht:t^3=d)(hj:j^2= -A)
    (hj0:j≠0)(h2:(2:K)≠0)(h1:s-r≠0)(htr:t-r≠0)(h3:t-s≠0)
    (w:Tri A)(eta:Q A)(he:QuadraticAlgebra.norm eta≠0)
    (hplus:∀ i,fixedPlus A j r s t w eta i≠0)
    (m:K)(hm:m≠0)(p:Fin 3→K)(hp:∀ i,p i≠0):
    ∃ x:Fin 6→K,QuadraticAlgebra.norm (lambdaPoly d A eta x)=m∧
      evalThree A j r s t (wPoly d A w eta x)=p∧
      ∀ i,p i*evalThree A (-j) r s t (wPoly d A w eta x) i=
        (m/QuadraticAlgebra.norm eta)*fixedPlus A j r s t w eta i*fixedMinus A j r s t w eta i:=by
  let p0:=fun i=>p i/fixedPlus A j r s t w eta i
  have hP:∀ i,p0 i≠0:=fun i=>div_ne_zero (hp i) (hplus i)
  obtain ⟨u,v,huv,hM,hW⟩:=torus_cover (m/QuadraticAlgebra.norm eta) (p0 0) (p0 1) (p0 2)
    (div_ne_zero hm he) (hP 0) (hP 1) (hP 2)
  have hW':Wp u v=p0:=by rw [hW];funext i;fin_cases i <;> rfl
  obtain ⟨x,hU,hV⟩:=six_coordinates A j r s t hj0 h2 h1 htr h3 u v
  change evalThree A j r s t (inputTri A x)=u at hU
  change evalThree A (-j) r s t (inputTri A x)=v at hV
  have H:=physical_monomials d A j r s t hsum hpair hr hs ht hj w eta x
  dsimp only at H
  rw [hU,hV] at H
  obtain ⟨HN,HP,HM⟩:=H
  have EH:evalThree A j r s t (wPoly d A w eta x)=p:=by
    funext i
    rw [HP i,hW']
    change fixedPlus A j r s t w eta i*p0 i=p i
    unfold p0
    rw [mul_comm,div_mul_cancel₀ _ (hplus i)]
  refine ⟨x,?_,EH,?_⟩
  · rw [HN,hM,mul_comm,div_mul_cancel₀ _ he]
  · intro i
    rw [←congrFun EH i,HP i,HM i]
    change (fixedPlus A j r s t w eta i*Wp u v i)*(fixedMinus A j r s t w eta i*Wm u v i)=_
    calc
      _=fixedPlus A j r s t w eta i*fixedMinus A j r s t w eta i*(Wp u v i*Wm u v i):=by ring
      _=_:=by rw [paired_product,hM];ring

/-- Exact leading coefficient extraction from both split branches. -/
theorem leading_sum (A j r s t:K)(w:Tri A):
    let c:=fun z=>evalTri A z j w+evalTri A z (-j) w
    (s-r)*(c t-c r)-(t-r)*(c s-c r)=2*(s-r)*(t-r)*(t-s)*(w 2).re:=by
  simp [evalTri,qEval]
  ring
#print axioms physical_cover
#print axioms leading_sum
end D5AtlasRawPhysicalCover

