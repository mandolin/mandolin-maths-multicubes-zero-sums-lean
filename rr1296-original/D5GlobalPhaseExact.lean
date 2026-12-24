import D5PhaseReplay
namespace D5GlobalPhaseExact
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5PhaseReplay
open D5PhasePolynomial D5ActualGuard
variable {K:Type*}[Field K]

noncomputable def wOut (d A:K)(w:Tri A)(eta:Q A)(x:Fin 6→K):Six d A:=
  mkSix d A (triCoords A (wPoly d A w eta x))

theorem lambda_unit (d A:K)(eta:Q A)(heta:IsUnit eta)(x:Fin 6→K)(hx:IsUnit (mkSix d A x)):
    IsUnit (lambdaPoly d A eta x):=by
  unfold lambdaPoly
  rw [←phase_norm]
  exact (heta.mul (hx.map (sixNorm d A))).star

/-- Exact global ordinary norm equations of the polynomial output,
    not merely its approximations at selected primes. -/
theorem actual_global_phase_norm (d A:K)(wstar:Six d A)(w:Tri A)
    (hw:phi d A wstar=liftTri d A w)(eta H0:Q A)(heta:IsUnit eta)
    (hPhase:sixNorm d A wstar*star eta=H0*eta)
    (x:Fin 6→K)(hx:IsUnit (mkSix d A x)):
    let W:=wOut d A w eta x
    let L:=lambdaPoly d A eta x
    W*star W=(scalar d A L*star (scalar d A L))*(wstar*star wstar) ∧
    sixNorm d A W=(L*star L)*L*H0:=by
  let W:=wOut d A w eta x
  let L:=lambdaPoly d A eta x
  let δ:=mkSix d A x
  have H:W*star δ=scalar d A L*wstar*δ:=actual_wPoly_cross_orig d A wstar w hw eta x
  have Hbar:star W*δ=star (scalar d A L)*star wstar*star δ:=by
    have HH:=congrArg star H
    simp only [star_mul,star_star] at HH
    calc
      _ = δ*star W := by ac_rfl
      _ = _ := by rw [HH];ac_rfl
  refine ⟨?_,?_⟩
  · have hu:IsUnit (δ*star δ):=hx.mul hx.star
    apply hu.mul_right_cancel
    calc
      (W*star W)*(δ*star δ)=(W*star δ)*(star W*δ):=by ac_rfl
      _ = _ := by rw [H,Hbar];ac_rfl
  · have hL:IsUnit L:=lambda_unit d A eta heta x hx
    have NL:L=star eta*star (sixNorm d A δ):=by
      unfold L lambdaPoly δ
      rw [←phase_norm,star_mul,mul_comm]
    have SL:star L=eta*sixNorm d A δ:=by
      unfold L lambdaPoly δ
      rw [←phase_norm,star_star]
    have HN:sixNorm d A W*star (sixNorm d A δ)=L^3*sixNorm d A wstar*sixNorm d A δ:=by
      have E:=congrArg (sixNorm d A) H
      simp only [map_mul,sixNorm_star,sixNorm_scalar] at E
      exact E
    apply hL.mul_right_cancel
    calc
      sixNorm d A W*L=(sixNorm d A W*star (sixNorm d A δ))*star eta:=by rw [NL];ac_rfl
      _=(L^3*sixNorm d A wstar*sixNorm d A δ)*star eta:=by rw [HN]
      _=(L^3*sixNorm d A δ)*(sixNorm d A wstar*star eta):=by ac_rfl
      _=(L^3*sixNorm d A δ)*(H0*eta):=by rw [hPhase]
      _=L^3*H0*(eta*sixNorm d A δ):=by ring
      _ = _ := by rw [←SL];ring

#print axioms actual_global_phase_norm
/-- The one fixed global scalar also preserves the exact two norm
    equations after dividing both w0 and lambda0. -/
theorem actual_phase_scale (d A t:K)(W wstar:Six d A)(L H0:Q A)
    (hW:W*star W=(scalar d A L*star (scalar d A L))*(wstar*star wstar))
    (hN:sixNorm d A W=(L*star L)*L*H0):
    let k:Q A:=QuadraticAlgebra.C t
    let W':=scalar d A k*W
    let L':=k*L
    W'*star W'=(scalar d A L'*star (scalar d A L'))*(wstar*star wstar) ∧
      sixNorm d A W'=(L'*star L')*L'*H0:=by
  let k:Q A:=QuadraticAlgebra.C t
  have hk:star k=k:=by
    unfold k
    ext <;> simp [re_star,im_star]
  refine ⟨?_,?_⟩
  · simp only [star_mul,map_mul]
    calc
      _ = (scalar d A k*star (scalar d A k))*(W*star W):=by ac_rfl
      _ = _ := by rw [hW]; dsimp [k]; ring
  · rw [map_mul,sixNorm_scalar,hN]
    simp only [star_mul]
    rw [show star (QuadraticAlgebra.C t:Q A)=QuadraticAlgebra.C t from hk]
    ring

#print axioms actual_phase_scale
end D5GlobalPhaseExact
