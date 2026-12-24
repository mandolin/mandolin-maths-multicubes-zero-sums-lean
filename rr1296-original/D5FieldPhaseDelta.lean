import D5FieldCayley
import D5GlobalEtaSameTarget
namespace D5FieldPhaseDelta
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5NormCoeffExact D5OuterLocalBridge
open D5CayleyDegree D5CayleyActual D5FieldCayley
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 500000

noncomputable def pairW (d A:K)(r s:Tri K):Six d A:=⟨mkTri d r,mkTri d s⟩
def scaleR (A:K)(L:Q A)(r s:Tri K):Tri K:=sub (scale L.re r) (scale (A*L.im) s)
def scaleS (A:K)(L:Q A)(r s:Tri K):Tri K:=add (scale L.im r) (scale L.re s)

theorem scalar_pair (d A:K)(L:Q A)(r s:Tri K):
    scalar d A L*pairW d A r s=pairW d A (scaleR A L r s) (scaleS A L r s):=by
  ext
  · change AdjoinRoot.of (cubicP d) L.re*mkTri d r+
      (-(AdjoinRoot.of (cubicP d) A))*(AdjoinRoot.of (cubicP d) L.im)*mkTri d s=mkTri d (scaleR A L r s)
    rw [scaleR,mk_sub,mk_scale,mk_scale,_root_.map_mul]
    ring
  · change AdjoinRoot.of (cubicP d) L.re*mkTri d s+
      AdjoinRoot.of (cubicP d) L.im*mkTri d r+0*AdjoinRoot.of (cubicP d) L.im*mkTri d s=mkTri d (scaleS A L r s)
    rw [scaleS,mk_add,mk_scale,mk_scale]
    ring

theorem delta_scaled (A:K)(L:Q A)(r s:Tri K):
    delta (scaleR A L r s) (scaleS A L r s)=QuadraticAlgebra.norm L*delta r s:=by
  unfold delta scaleR scaleS scale sub add
  rw [QuadraticAlgebra.norm_def]
  simp
  ring

theorem pair_norm_beta (d A C0 Z:K)(r s:Tri K)
    (h:(mkTri d r)^2+AdjoinRoot.of (cubicP d) A*(mkTri d s)^2=
      AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d))):
    pairW d A r s*star (pairW d A r s)=beta d A C0 Z:=by
  ext
  · simp only [pairW,re_mul,re_star,im_star,zero_mul,add_zero,neg_mul,mul_neg,neg_neg,beta]
    simpa only [pow_two,mul_assoc] using h
  · simp only [pairW,im_mul,re_star,im_star,zero_mul,add_zero,mul_neg,beta]
    ring

/-- In characteristic zero (including p=2,3), for the supplied
    ORIGINAL beta norm and H norm, a genuine local phase witness has
    m ≠0 and Delta ≠0. This does not claim the residue unit bound. -/
theorem field_phase_delta (d A C0 Z:K)(hd:d≠0)(hA:A≠0)(hC:C0≠0)(hZ:Z^3-d≠0)
    (H:Q A)(hH:QuadraticAlgebra.norm H=C0*(Z^3-d))
    (wstar:Six d A)(hW:wstar*star wstar=beta d A C0 Z):
    ∃ r s:Tri K,∃ L:Q A,IsUnit L ∧ delta r s≠0 ∧
      pairW d A r s*star (pairW d A r s)=(scalar d A L*star (scalar d A L))*beta d A C0 Z ∧
      sixNorm d A (pairW d A r s)=(L*star L)*L*((QuadraticAlgebra.C C0:Q A)*H):=by
  obtain ⟨r,s,hD,hn⟩:=field_beta_delta d A C0 Z hd hA hC hZ wstar hW
  let W:=pairW d A r s
  let H0:Q A:=QuadraticAlgebra.C C0*H
  have HB:W*star W=beta d A C0 Z:=pair_norm_beta d A C0 Z r s hn
  letI:Infinite K:=Infinite.of_injective (Nat.cast:ℕ→K) Nat.cast_injective
  obtain ⟨hw,hh,eta,he,hPhase⟩:=D5GlobalEtaSameTarget.eta0_same_W d A C0 Z hA (by norm_num) hC hZ H hH W HB
  let L:=star eta
  have hL:IsUnit L:=he.star
  have hM:QuadraticAlgebra.norm L≠0:=isUnit_iff_ne_zero.mp (hL.map (QuadraticAlgebra.norm (R:=K) (a:=-A) (b:=0)))
  refine ⟨scaleR A L r s,scaleS A L r s,L,hL,?_,?_,?_⟩
  · rw [delta_scaled]
    exact mul_ne_zero hM (isUnit_iff_ne_zero.mp hD)
  · rw [←scalar_pair]
    change (scalar d A L*W)*star (scalar d A L*W)=(scalar d A L*star (scalar d A L))*beta d A C0 Z
    rw [star_mul,←HB]
    ring
  · rw [←scalar_pair,map_mul,sixNorm_scalar]
    change L^3*sixNorm d A W=(L*star L)*L*H0
    have hP:sixNorm d A W*L=H0*eta:=hPhase
    calc
      _=L^2*(sixNorm d A W*L):=by ring
      _=L^2*(H0*eta):=by rw [hP]
      _=_:=by have HH:star L=eta:=star_star eta;rw [HH];ring

#print axioms field_phase_delta
end D5FieldPhaseDelta
