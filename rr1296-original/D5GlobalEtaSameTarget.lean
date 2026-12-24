import D5ActualPhaseInverse
namespace D5GlobalEtaSameTarget
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5Hilbert90Scalar D5Hilbert90Cubic
open D5NormCoeffExact D5NormDivisibility D5CubicAdjActual
variable {K:Type*}[Field K][Infinite K]

/-- True norm-one element in original quadratic algebra has a unit
    Hilbert90 numerator in that same algebra. -/
theorem base_eta0 (A:K)(hA:A≠0)(h2:(2:K)≠0)(u:Q A)
    (hu:u.re^2+A*u.im^2=1):
    ∃ eta0:Q A,IsUnit eta0 ∧ eta0=u*star eta0:=by
  obtain ⟨t,ht⟩:=common_scalar (RingHom.id K) A (fun _=>u.re) (fun _=>u.im) hA h2
  let v:=candidate A u t
  have hN:QuadraticAlgebra.norm v≠0:=by
    rw [candidate_norm A u t hu]
    have H:=ht 0
    change (normPoly A u.re u.im).eval t≠0 at H
    rw [normPoly_eval] at H
    exact H
  have hV:IsUnit (v*star v):=by rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star];exact (isUnit_iff_ne_zero.mpr hN).map _
  exact ⟨v,isUnit_of_mul_isUnit_left hV,candidate_relation A u t hu⟩

/-- Actual same-W eta0 from a single global Hasse norm witness wstar.
    Original β and H share C0 and Z^3−d; all denominators nonzero
    follow from original open conditions. No external Hilbert90. -/
theorem eta0_same_W (d A C0 Z:K)(hA:A≠0)(h2:(2:K)≠0)(hC:C0≠0)(hZ:Z^3-d≠0)
    (H:Q A)(hH:QuadraticAlgebra.norm H=C0*(Z^3-d))
    (wstar:Six d A)
    (hW:wstar*star wstar=⟨AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)),0⟩):
    IsUnit wstar ∧ IsUnit ((QuadraticAlgebra.C C0:Q A)*H) ∧
      ∃ eta0:Q A,IsUnit eta0∧sixNorm d A wstar*star eta0=((QuadraticAlgebra.C C0:Q A)*H)*eta0:=by
  let B0:=AdjoinRoot (cubicP d)
  let β:=AdjoinRoot.mk (cubicP d) (quad (C0*Z) (-C0) 0)
  have hβ:β=AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
    unfold β quad
    simp only [map_add,map_mul,map_zero,zero_mul,add_zero,map_neg,AdjoinRoot.mk_C]
    rw [show AdjoinRoot.mk (cubicP d) X=AdjoinRoot.root (cubicP d) from rfl]
    ring
  have hNβ:N d (C0*Z) (-C0) 0=C0^3*(Z^3-d):=by unfold N;ring
  have hb:IsUnit β:=quad_unit _ _ _ _ (by rw [hNβ];exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hC) hZ))
  have hwb:IsUnit (wstar*star wstar):=by
    rw [hW,←hβ]
    change IsUnit ((algebraMap B0 (Six d A)) β)
    exact hb.map _
  have hw:IsUnit wstar:=isUnit_of_mul_isUnit_left hwb
  let H0:Q A:=QuadraticAlgebra.C C0*H
  have hH0:QuadraticAlgebra.norm H0=C0^3*(Z^3-d):=by
    unfold H0
    rw [map_mul,hH]
    have HH:QuadraticAlgebra.norm (QuadraticAlgebra.C C0:Q A)=C0^2:=by
      rw [QuadraticAlgebra.norm_def];simp only [re_C,im_C,mul_zero,zero_mul,add_zero,sub_zero,pow_two]
    rw [HH];ring
  have hH0prod:IsUnit (H0*star H0):=by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,hH0]
    exact (isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hC) hZ)).map _
  have hHU:IsUnit H0:=isUnit_of_mul_isUnit_left hH0prod
  let Nw:=sixNorm d A wstar
  have Hn:Nw*star Nw=H0*star H0:=by
    have HW:=congrArg (sixNorm d A) hW
    rw [←hβ] at HW
    have hz:(0:B0)=AdjoinRoot.mk (cubicP d) (quad 0 0 0):=by simp [quad]
    have HRep:(⟨β,0⟩:Six d A)=
        ⟨AdjoinRoot.mk (cubicP d) (quad (C0*Z) (-C0) 0),
          AdjoinRoot.mk (cubicP d) (quad 0 0 0)⟩:=by
      ext
      · rfl
      · exact hz
    rw [HRep] at HW
    simp only [map_mul,sixNorm_star,sixNorm_quad] at HW
    have H: N (QuadraticAlgebra.C d:Q A) ⟨C0*Z,0⟩ ⟨-C0,0⟩ ⟨0,0⟩=
        QuadraticAlgebra.C (C0^3*(Z^3-d)):=by
      change N (algebraMap K (Q A) d) (algebraMap K (Q A) (C0*Z)) (algebraMap K (Q A) (-C0)) 0=_
      rw [←map_zero (algebraMap K (Q A)),D5QuadraticCubicNorm.N_map,hNβ]
      rfl
    rw [H] at HW
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star H0,hH0]
    exact HW
  let k:Q A:=((hHU.unit⁻¹:(Q A)ˣ):Q A)
  have hk:k*H0=1:=by
    calc
      _=k*(hHU.unit:Q A):=congrArg (fun x:Q A=>k*x) hHU.unit_spec.symm
      _=1:=Units.inv_mul _
  have hks:star H0*star k=1:=by
    calc
      _=star (k*H0):=(star_mul k H0).symm
      _=1:=by rw [hk,star_one]
  let eta:=Nw*k
  have hE:eta*star eta=1:=by
    unfold eta
    rw [star_mul]
    calc
      _=(Nw*star Nw)*k*star k:=by ring
      _=(k*H0)*(star H0*star k):=by rw [Hn];ring
      _=1:=by rw [hk,hks,one_mul]
  have hEn:QuadraticAlgebra.norm eta=1:=by
    apply QuadraticAlgebra.algebraMap_injective
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,hE,map_one]
  have hE':eta.re^2+A*eta.im^2=1:=by rw [QuadraticAlgebra.norm_def] at hEn;linear_combination hEn
  obtain ⟨eta0,hη,hR⟩:=base_eta0 A hA h2 eta hE'
  refine ⟨hw,hHU,eta0,hη,?_⟩
  change Nw*star eta0=H0*eta0
  calc
    _=Nw*star eta0*(k*H0):=by rw [hk,mul_one]
    _=H0*(eta*star eta0):=by unfold eta;ring
    _=H0*eta0:=congrArg (fun z:Q A=>H0*z) hR.symm

#print axioms base_eta0
#print axioms eta0_same_W
end D5GlobalEtaSameTarget
