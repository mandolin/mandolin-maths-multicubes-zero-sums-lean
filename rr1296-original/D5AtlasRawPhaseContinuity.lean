import D5AtlasRawPhaseIFT
namespace D5AtlasRawPhaseContinuity
open D5AtlasRawPhaseIFT D5SixNormBridge QuadraticAlgebra
variable {K:Type*}[NontriviallyNormedField K]
def phaseCoords (x:Fin 7→K):Fin 2→K:=
  let q:=adjusted (x 0) ⟨x 1,x 2⟩ ⟨x 3,x 4⟩ ⟨x 5,x 6⟩
  ![q.re,q.im]
theorem phase_continuousAt (x:Fin 7→K)(hn:x 1^2+x 0*x 2^2≠0):
    ContinuousAt phaseCoords x:=by
  have hn' : x 1*x 1+x 0*x 2*x 2≠0:=by simpa [pow_two,mul_assoc] using hn
  have H0:ContinuousAt (fun y:Fin 7→K=>y 1*y 1+y 0*y 2*y 2) x:=by fun_prop
  have H1:ContinuousAt (fun y:Fin 7→K=>(y 1*y 1+y 0*y 2*y 2)⁻¹) x:=H0.inv₀ hn'
  apply continuousAt_pi.2
  intro i
  fin_cases i
  · have P:ContinuousAt (fun y:Fin 7→K=> (y 3*y 5+y 0*y 4*y 6)*y 1+y 0*(-(y 3*y 6)+y 4*y 5)*y 2) x:=by fun_prop
    have H:=((continuous_apply (5:Fin 7)).continuousAt.add (P.mul H1)).mul (continuousAt_const (y:=(2:K)⁻¹))
    convert H using 1
    funext y; simp [phaseCoords,adjusted,re_mul,im_mul,re_star,im_star,re_add,im_add,QuadraticAlgebra.norm_def,Pi.add_apply,Pi.mul_apply]
  · have P:ContinuousAt (fun y:Fin 7→K=> -((y 3*y 5+y 0*y 4*y 6)*y 2)+(-(y 3*y 6)+y 4*y 5)*y 1) x:=by fun_prop
    have H:=((continuous_apply (6:Fin 7)).continuousAt.add (P.mul H1)).mul (continuousAt_const (y:=(2:K)⁻¹))
    convert H using 1
    funext y; simp [phaseCoords,adjusted,re_mul,im_mul,re_star,im_star,re_add,im_add,QuadraticAlgebra.norm_def,Pi.add_apply,Pi.mul_apply]
/-- Same nonzero p-adic output valuations in a genuine open
neighborhood of the base image, after any continuous-at-base map. -/
theorem finite_norms_open {X:Type*}[TopologicalSpace X]{n:ℕ}(f:X→Fin n→K)(x:X)
    (H:ContinuousAt f x)(hn:∀ i,f x i≠0):
    ∀ᶠ y in nhds x,∀ i,‖f y i-f x i‖<‖f x i‖:=by
  have J(i:Fin n):ContinuousAt (fun y=>‖f y i-f x i‖) x:=
    ((continuous_apply i).continuousAt.comp H |>.sub continuousAt_const).norm
  apply Filter.eventually_all.mpr
  intro i
  apply (J i).eventually_lt continuousAt_const
  simpa using (norm_pos_iff.mpr (hn i))
#print axioms phase_continuousAt
#print axioms finite_norms_open
end D5AtlasRawPhaseContinuity







