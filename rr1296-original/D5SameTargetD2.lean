import D5SameTargetNonunit
namespace D5SameTargetD2
open Polynomial QuadraticAlgebra D5SixNormBridge D5PhasePolynomial D5NormCoeffExact D5NormDivisibility
open D5ActualCommonScale D5SameTargetLocal D5OuterLocalUUnits D5PadicD2FullPhase

/-- Actual D2' branch at its entire original ideal power. The
    original full precision relation survives the conversion to a
    generic phase witness (not reduced merely modulo p). -/
theorem common_D2_witness (p:PrimePlace)(d U V c Z X Y:ℚ)
    (q:CommonUV p d U V c Z X Y)(n:ℕ)(hn:n≠0)
    (hD:4*d= -(U^3+V^3))(hC:V*Y^2+U*X^2=c*(Z^3-d))(hc:3*c+4=0)
    (hU:q.U0∈(IsLocalRing.maximalIdeal ℤ_[p.val])^n)
    (hZ:q.Z0+q.V0∈(IsLocalRing.maximalIdeal ℤ_[p.val])^n)
    (hY:q.Y0-q.V0∈(IsLocalRing.maximalIdeal ℤ_[p.val])^n)
    (hV:PadicInt.toZMod q.V0≠0)(hc0:PadicInt.toZMod q.c0≠0)
    (h2:(2:ZMod p.val)≠0)(i3:ℤ_[p.val])(h3:3*i3=1):
    ∃ r a e g b s T H m:ℤ_[p.val],
      PhaseWitness q.d0 q.U0 q.V0 q.c0 q.Z0 q.X0 q.Y0 r a e g b s T H m ∧
      let rho:=Ideal.Quotient.mk ((IsLocalRing.maximalIdeal ℤ_[p.val])^n)
      let Vu:ℤ_[p.val]ˣ:=(D5PadicSplitUnits.unit_of_residue_ne_zero _ hV).unit
      let iv:ℤ_[p.val]:=↑(Vu⁻¹)
      rho r=rho T*rho (2*i3) ∧ rho a=rho T*rho (4*i3*iv) ∧ rho e=rho T*rho (-4*i3*iv^2):=by
  obtain ⟨HD,HC⟩:=common_integral_eq p d U V c Z X Y q hD hC
  let Vu:ℤ_[p.val]ˣ:=(D5PadicSplitUnits.unit_of_residue_ne_zero _ hV).unit
  have hv:(Vu:ℤ_[p.val])=q.V0:=(D5PadicSplitUnits.unit_of_residue_ne_zero _ hV).unit_spec
  have HD':4*q.d0+q.U0^3+(Vu:ℤ_[p.val])^3=0:=by rw [hv,HD];ring
  have HC':(Vu:ℤ_[p.val])*q.Y0^2+q.U0*q.X0^2=q.c0*(q.Z0^3-q.d0):=by rw [hv];exact HC
  have hcc:3*q.c0+4=0:=by
    let f:ℤ_[p.val]→+*LF p:=PadicInt.Coe.ringHom
    apply Subtype.coe_injective
    change f (3*q.c0+4)=f 0
    simp only [map_add,map_mul,map_ofNat,map_zero]
    change (3:LF p)*(q.c0:LF p)+4=0
    rw [q.c_eq]
    exact_mod_cast hc
  have hZ':q.Z0+(Vu:ℤ_[p.val])∈(IsLocalRing.maximalIdeal ℤ_[p.val])^n:=by rw [hv];exact hZ
  have hY':q.Y0-(Vu:ℤ_[p.val])∈(IsLocalRing.maximalIdeal ℤ_[p.val])^n:=by rw [hv];exact hY
  obtain ⟨r,a,e,t,h,hh⟩:=padic_D2_full_phase q.d0 q.U0 q.c0 q.Z0 q.X0 q.Y0 i3 Vu n hn hU hZ' hY' HD' hcc h3 h2
    (D5PadicSplitUnits.unit_of_residue_ne_zero _ hc0) HC'
  dsimp only at hh
  let T:=1+t
  let H:=-h
  let m:=T^2+q.U0*q.V0*H^2
  obtain ⟨hr,ha,he,hm,hDelta,hNorm,hDet⟩:=hh
  rw [hv] at hm hDelta hNorm hDet
  refine ⟨T*r,T*a-q.U0*H,T*e,q.V0*H*r,T+q.V0*H*a,q.V0*H*e,T,H,m,⟨rfl,hm,hDelta,hNorm,hDet⟩,?_⟩
  exact ⟨hr,ha,he⟩

#print axioms common_D2_witness
end D5SameTargetD2
