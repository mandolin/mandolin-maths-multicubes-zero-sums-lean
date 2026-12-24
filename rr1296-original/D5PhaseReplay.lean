import D5PhasePolynomial
namespace D5PhaseReplay
open Polynomial QuadraticAlgebra D5NormCoeffExact D5SixNormBridge D5SixNormLaws
open D5PhasePolynomial D5ActualGuard D5GeneralCubicRepr D5NormDivisibility
variable {K:Type*}[Field K]

theorem mkSix_surj (d A:K)(u:Six d A):∃ x:Fin 6→K,mkSix d A x=u:=by
  obtain ⟨r,a,e,hr⟩:=cubic_repr d u.re
  obtain ⟨g,b,s,hs⟩:=cubic_repr d u.im
  refine ⟨![r,a,e,g,b,s],?_⟩
  change (⟨AdjoinRoot.mk (cubicP d) (quad r a e),AdjoinRoot.mk (cubicP d) (quad g b s)⟩:Six d A)=u
  ext
  · exact hr.symm
  · exact hs.symm

theorem mkSix_inj (d A:K)(x y:Fin 6→K)(h:mkSix d A x=mkSix d A y):x=y:=by
  have H0:=congrArg QuadraticAlgebra.re h
  have H1:=congrArg QuadraticAlgebra.im h
  obtain ⟨h0,h1,h2⟩:=mk_quad_inj d _ _ _ _ _ _ H0
  obtain ⟨h3,h4,h5⟩:=mk_quad_inj d _ _ _ _ _ _ H1
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

def triCoords (A:K)(w:Tri A):Fin 6→K:=![ (w 0).re,(w 1).re,(w 2).re,(w 0).im,(w 1).im,(w 2).im]

theorem input_coords (A:K)(w:Tri A):
    inputTri A (triCoords A w)=w:=by
  funext i
  fin_cases i <;> ext <;> rfl

theorem input_inj (A:K)(x y:Fin 6→K)(h:inputTri A x=inputTri A y):x=y:=by
  have h0:=congrArg (fun t:Tri A=>(t 0).re) h
  have h1:=congrArg (fun t:Tri A=>(t 1).re) h
  have h2:=congrArg (fun t:Tri A=>(t 2).re) h
  have h3:=congrArg (fun t:Tri A=>(t 0).im) h
  have h4:=congrArg (fun t:Tri A=>(t 1).im) h
  have h5:=congrArg (fun t:Tri A=>(t 2).im) h
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem liftTri_inj (d A:K)(x y:Tri A)(h:liftTri d A x=liftTri d A y):x=y:=by
  obtain ⟨h0,h1,h2⟩:=mk_quad_inj (QuadraticAlgebra.C d:Q A) _ _ _ _ _ _ h
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem phi_inj (d A:K):Function.Injective (phi d A):=by
  intro u v h
  obtain ⟨x,rfl⟩:=mkSix_surj d A u
  obtain ⟨y,rfl⟩:=mkSix_surj d A v
  rw [phi_input,phi_input] at h
  rw [input_inj A x y (liftTri_inj d A _ _ h)]

/-- Lift polynomial w0 back to the original six-dimensional quotient. -/
theorem actual_wPoly_cross_orig (d A:K)(wstar:Six d A)(w:Tri A)
    (hw:phi d A wstar=liftTri d A w)(eta:Q A)(x:Fin 6→K):
    mkSix d A (triCoords A (wPoly d A w eta x))*star (mkSix d A x)=
      scalar d A (lambdaPoly d A eta x)*wstar*mkSix d A x:=by
  apply phi_inj d A
  rw [map_mul,phi_input,input_coords]
  exact actual_wPoly_cross d A wstar w hw eta x

/-- Same local exact w'=R*w and lambda'=R*lambda follow without
    dividing by a variable polynomial. Only the already proven unit δ. -/
theorem actual_local_phase_replay (d A:K)(wstar wloc:Six d A)(w:Tri A)
    (hw:phi d A wstar=liftTri d A w)(eta L:Q A)(x:Fin 6→K)(R:K)
    (hx:IsUnit (mkSix d A x))
    (hW:wloc*star (mkSix d A x)=scalar d A L*wstar*mkSix d A x)
    (hL:star (eta*sixNorm d A (mkSix d A x))=QuadraticAlgebra.C R*L):
    lambdaPoly d A eta x=QuadraticAlgebra.C R*L ∧
    mkSix d A (triCoords A (wPoly d A w eta x))=scalar d A (QuadraticAlgebra.C R)*wloc:=by
  have HL:lambdaPoly d A eta x=QuadraticAlgebra.C R*L:=by
    unfold lambdaPoly
    rw [←phase_norm]
    exact hL
  refine ⟨HL,?_⟩
  have hb:IsUnit (star (mkSix d A x)):=hx.star
  apply hb.mul_right_cancel
  rw [actual_wPoly_cross_orig d A wstar w hw eta x,HL,map_mul]
  calc
    _ = scalar d A (QuadraticAlgebra.C R)*(scalar d A L*wstar*mkSix d A x):=by ac_rfl
    _ = _ := by rw [←hW]; ac_rfl

#print axioms mkSix_surj
#print axioms phi_inj
#print axioms actual_wPoly_cross_orig
#print axioms actual_local_phase_replay
end D5PhaseReplay
