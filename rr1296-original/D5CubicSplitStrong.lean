import D5CubicCRTNorm
namespace D5CubicSplitStrong
open D5NormDivisibility D5CubicCRTNorm
variable {R:Type*}[CommRing R]

/-- Exact norm product of a split pair even when H+,H− both nonunits.
    The only inverse is the unit quadratic cofactor Q(Z) (and 3α²);
    no division by a nonunit original H. -/
theorem split_original_norm_pair_delta (α Z C Hplus Hminus:R)
    (hα:IsUnit (3*α^2))(hQ:IsUnit (Z^2+α*Z+α^2))
    (hH:Hplus*Hminus=C*(Z^3-α^3)):
    ∃ r a e x y z:R,
      r*x+α^3*(a*z+e*y)=C*Z ∧
      r*y+a*x+α^3*e*z= -C ∧
      r*z+a*y+e*x=0 ∧
      N (α^3) r a e=Hplus ∧ N (α^3) x y z=Hminus*C^2 ∧
      a*z-e*y=C*e ∧ (3*α^2)*e=Hplus-1:=by
  let k:=↑(hα.unit⁻¹)
  have hk:k*(3*α^2)=1:=by
    calc
      _=(k:R)*(hα.unit:R):=congrArg (fun t:R=>(k:R)*t) hα.unit_spec.symm
      _=1:=Units.inv_mul _
  let q:=↑(hQ.unit⁻¹)
  have hq:q*(Z^2+α*Z+α^2)=1:=by
    calc
      _=(q:R)*(hQ.unit:R):=congrArg (fun t:R=>(q:R)*t) hQ.unit_spec.symm
      _=1:=Units.inv_mul _
  let v:=q*Hminus
  let e:=k*(Hplus-1-α*0)
  let a:=0+α*e
  let r:=1+α^2*e
  let z:=k*(v-C*Z-α*(-C))
  let y:= -C+α*z
  let x:=C*Z+α^2*z
  have ⟨h0,h1,h2⟩:=lift_coords α k Hplus 1 0 hk
  change r+α*a+α^2*e=Hplus at h0
  change r-α^2*e=1 at h1
  change a-α*e=0 at h2
  have ⟨h3,h4,h5⟩:=lift_coords α k v (C*Z) (-C) hk
  change x+α*y+α^2*z=v at h3
  change x-α^2*z=C*Z at h4
  change y-α*z= -C at h5
  have hv:Hplus*v=C*(Z-α):=by
    dsimp [v]
    calc
      _=q*(Hplus*Hminus):=by ring
      _=q*(C*(Z^3-α^3)):=by rw [hH]
      _=(q*(Z^2+α*Z+α^2))*(C*(Z-α)):=by ring
      _=C*(Z-α):=by rw [hq,one_mul]
  obtain ⟨M₀,M₁,M₂⟩:=mul_eval α r a e x y z
  simp only [h0,h1,h2,h3,h4,h5,hv,one_mul,zero_mul,mul_zero,sub_zero,add_zero] at M₀ M₁ M₂
  let B:=r*x+α^3*(a*z+e*y)
  let A:=r*y+a*x+α^3*e*z
  let E:=r*z+a*y+e*x
  have hB:B+α*A+α^2*E=C*Z+α*(-C)+α^2*0:=by
    change _=_;rw [M₀];ring
  have hA:B-α^2*E=C*Z-α^2*0:=by simpa [B,A,E] using M₁
  have hE:A-α*E= -C-α*0:=by simpa [B,A,E] using M₂
  obtain ⟨B₀,A₀,E₀⟩:=coords_injective α B A E (C*Z) (-C) 0 hα hB hA hE
  refine ⟨r,a,e,x,y,z,B₀,A₀,E₀,?_,?_,?_,?_⟩
  · rw [norm_factor,h0,h1,h2];ring
  · rw [norm_factor,h3,h4,h5]
    calc
      _=v*C^2*(Z^2+α*Z+α^2):=by ring
      _=Hminus*C^2:=by dsimp [v];linear_combination (Hminus*C^2)*hq

  · dsimp [a,y];ring
  · dsimp [e];linear_combination (Hplus-1)*hk

#print axioms split_original_norm_pair_delta
end D5CubicSplitStrong
