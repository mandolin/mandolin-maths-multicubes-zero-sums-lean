import D5SameTargetLocal
import D5CayleyUnitNonzero
import D5ActualPadicAvoid
namespace D5FieldCayley
open Polynomial QuadraticAlgebra D5SixNormBridge D5NormCoeffExact D5ActualGuard D5OuterLocalBridge
open D5CayleyDegree D5CayleyEval D5CayleyActual D5CayleyUnitNonzero
open D5GeneralCubicRepr D5ActualPadicAvoid
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1000000

private theorem tri_ext {v w:Tri K}(hr:v.r=w.r)(ha:v.a=w.a)(he:v.e=w.e):v=w:=by
  cases v;cases w
  simp only [Tri.mk.injEq] at *
  exact ⟨hr,ha,he⟩

/-- Characteristic zero (hence also Q_2,Q_3): once the actual beta
    norm is supplied, a Cayley move gives nonzero Delta in the same
    cubic quotient. No unit assumption at the residue field. -/
theorem field_beta_delta (d A C0 Z:K)(hd:d≠0)(hA:A≠0)(hC:C0≠0)(hZ:Z^3-d≠0)
    (wstar:Six d A)(hW:wstar*star wstar=beta d A C0 Z):
    ∃ r s:Tri K,IsUnit (delta r s) ∧
      (mkTri d r)^2+AdjoinRoot.of (cubicP d) A*(mkTri d s)^2=
        AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
  obtain ⟨r0,r1,r2,hr⟩:=cubic_repr d wstar.re
  obtain ⟨s0,s1,s2,hs⟩:=cubic_repr d wstar.im
  let r:Tri K:=⟨r0,r1,r2⟩
  let s:Tri K:=⟨s0,s1,s2⟩
  have hnorm:(mkTri d r)^2+AdjoinRoot.of (cubicP d) A*(mkTri d s)^2=
      AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
    have hR:mkTri d r=wstar.re:=hr.symm
    have hS:mkTri d s=wstar.im:=hs.symm
    rw [hR,hS,pow_two,pow_two]
    have E:=congrArg QuadraticAlgebra.re hW
    simpa only [re_mul,re_star,im_star,zero_mul,add_zero,neg_mul,mul_neg,neg_neg,mul_assoc,beta] using E
  let B:Tri K:=⟨C0*Z,-C0,0⟩
  have hB:mkTri d B=AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
    simp only [mkTri,B,quad,map_zero,map_neg,_root_.map_mul,_root_.map_add,zero_mul,add_zero,AdjoinRoot.mk_C]
    change AdjoinRoot.of (cubicP d) C0*AdjoinRoot.of (cubicP d) Z+
      -(AdjoinRoot.of (cubicP d) C0)*AdjoinRoot.root (cubicP d)=_
    ring
  let Q:=add (mul d r r) (scale A (mul d s s))
  have hTri:mkTri d Q=mkTri d B:=by
    unfold Q
    rw [mk_add,mk_mul,mk_scale,mk_mul,hB]
    simpa only [pow_two] using hnorm
  have Htri:Q=B:=by
    obtain ⟨hr',ha',he'⟩:=mk_quad_inj d Q.r Q.a Q.e B.r B.a B.e hTri
    exact tri_ext hr' ha' he'
  have hNZ:=unit_beta_bad_nonzero d A C0 Z r s hd hA (by norm_num) (by norm_num) hC hZ Htri
  obtain ⟨x,hx⟩:=integer_grid_nonzero 3 _ hNZ (fun _ z=>(z:K)) (fun _=>Int.cast_injective)
  let L:Tri K:=⟨(x 0:K),(x 1:K),(x 2:K)⟩
  have hv:bad d A r s L≠0:=by
    have E:=D5CayleyEval.actual_bad_eval d A r s (fun i=>(x i:K))
    exact fun h=>hx (E.trans h)
  obtain ⟨r',s',hD,hW'⟩:=bad_unit_works d A r s L (isUnit_iff_ne_zero.mpr hv)
  exact ⟨r',s',hD,hW'.trans hnorm⟩

#print axioms field_beta_delta
end D5FieldCayley
