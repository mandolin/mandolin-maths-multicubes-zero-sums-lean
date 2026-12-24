import D5AtlasRawVandermonde
namespace D5AtlasRawDeltaDet
open QuadraticAlgebra D5AtlasRawDeltaSplit D5PhasePolynomial D5SixNormBridge
variable {K:Type*}[Field K]
def cross (A:K)(w:Tri A):K:=(w 2).re*(w 1).im-(w 1).re*(w 2).im
def detConst (x y:Fin 3→K):K:=
    x 1*y 2-x 2*y 1-(x 0*y 2-x 2*y 0)+(x 0*y 1-x 1*y 0)
theorem actual_det (A j r s t:K)(w:Tri A):
    detConst ![evalTri A r j w,evalTri A s j w,evalTri A t j w]
      ![evalTri A r (-j) w,evalTri A s (-j) w,evalTri A t (-j) w]=
      2*j*(s-r)*(t-r)*(t-s)*cross A w:=by
  simp [detConst,evalTri,qEval,cross]
  ring
/-- One-zero split boundary with opposite branch supported only
    at this zero root. The exact physical Delta proxy is nonzero
    modulo any field where distinct positive values remain. -/
theorem actual_boundary_delta (A j r s t:K)(w:Tri A)(u v z:K)
    (hu:u≠v)(hz:z≠0)
    (hplus:![evalTri A r j w,evalTri A s j w,evalTri A t j w]=![0,u,v])
    (hminus:![evalTri A r (-j) w,evalTri A s (-j) w,evalTri A t (-j) w]=![z,0,0]):
    cross A w≠0:=by
  have H:=actual_det A j r s t w
  rw [hplus,hminus] at H
  simp [detConst] at H
  intro E
  rw [E,mul_zero] at H
  have H0:z*(v-u)=0:=by linear_combination H
  exact mul_ne_zero hz (sub_ne_zero.mpr (Ne.symm hu)) H0

theorem original_delta_proxy (A V f0 a e g0 b s:K)(w:Tri A)
    (hw:w=![⟨V*f0,g0⟩,⟨V*a,b⟩,⟨V*e,s⟩]):
    cross A w=V*(e*b-s*a):=by
  rw [hw]
  simp [cross]
  ring
#print axioms actual_det
#print axioms actual_boundary_delta
#print axioms original_delta_proxy
end D5AtlasRawDeltaDet

