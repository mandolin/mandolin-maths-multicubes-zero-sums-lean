import D5CubicAdjActual
namespace D5D2DeepApprox
open Polynomial D5NormCoeffExact D5D2ExactResidue D5ActualPadicNorm
variable {R:Type*}[CommRing R][Nontrivial R]

/-- Transfer all three residual coefficients into the mapped ideal,
    with the same original cubic basis. -/
theorem quad_mem_map (I:Ideal R)(d r a e:R)
    (hr:r∈I)(ha:a∈I)(he:e∈I):
    AdjoinRoot.mk (cubicP d) (quad r a e)∈I.map (AdjoinRoot.of (cubicP d)):=by
  simp only [quad,map_add,map_mul,map_pow,AdjoinRoot.mk_C]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mem_map_of_mem _ hr)
      (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)))
      (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ he))

/-- D2 root residual certificate at any ideal power, not merely mod p.
    All original coefficient equalities are transported into the
    actual cubic quotient, where Hensel may operate. -/
theorem actual_D2_approx (I:Ideal R)(n:ℕ)[Nontrivial (R ⧸ I^n)](d U V c Z i3 iV:R)
    (hU:U∈I^n)
    (h3:3*Ideal.Quotient.mk (I^n) i3=1)
    (hV:Ideal.Quotient.mk (I^n) V*Ideal.Quotient.mk (I^n) iV=1)
    (hd:4*Ideal.Quotient.mk (I^n) d+(Ideal.Quotient.mk (I^n) V)^3=0)
    (hc:3*Ideal.Quotient.mk (I^n) c+4=0)
    (hZ:Ideal.Quotient.mk (I^n) Z= -(Ideal.Quotient.mk (I^n) V)):
    let A:=AdjoinRoot (cubicP d)
    let of:=AdjoinRoot.of (cubicP d)
    let f₀:=AdjoinRoot.mk (cubicP d) (quad (2*i3) (4*i3*iV) (-4*i3*iV^2))
    of V*f₀^2+of U*(AdjoinRoot.root (cubicP d))^2-of c*(of Z-AdjoinRoot.root (cubicP d))∈(I.map of)^n:=by
  let rho:=Ideal.Quotient.mk (I^n)
  let r:=2*i3
  let a:=4*i3*iV
  let e:= -4*i3*iV^2
  have H:=actual_D2_coeffs (rho d) (rho V) (rho Z) (rho c) (rho i3) (rho iV) h3 hV hd hc hZ
  have H0:V*(r^2+2*d*a*e)-c*Z∈I^n:=by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change rho (V*(r^2+2*d*a*e)-c*Z)=0
    simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,map_neg,r,a,e,H.1,sub_self]
  have H1:V*(2*r*a+d*e^2)+c∈I^n:=by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change rho (V*(2*r*a+d*e^2)+c)=0
    simp only [map_add,map_mul,map_pow,map_ofNat,map_neg,r,a,e,H.2.1,neg_add_cancel]
  have H2:V*(a^2+2*r*e)∈I^n:=by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change rho (V*(a^2+2*r*e))=0
    simp only [map_mul,map_add,map_pow,map_ofNat,map_neg,r,a,e,H.2.2.1]
  let A:=AdjoinRoot (cubicP d)
  let of:=AdjoinRoot.of (cubicP d)
  have Hu: of U∈(I.map of)^n:=by rw [←Ideal.map_pow];exact Ideal.mem_map_of_mem _ hU
  have HH :=quad_mem_map (I^n) d _ _ _ H0 H1 H2
  rw [Ideal.map_pow] at HH
  have HE:of V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2-of c*(of Z-AdjoinRoot.root (cubicP d))=
      AdjoinRoot.mk (cubicP d) (quad (V*(r^2+2*d*a*e)-c*Z) (V*(2*r*a+d*e^2)+c) (V*(a^2+2*r*e))) :=by
    rw [mk_quad_square]
    change AdjoinRoot.mk (cubicP d) (C V)*AdjoinRoot.mk (cubicP d) _-
      AdjoinRoot.mk (cubicP d) (C c)*(AdjoinRoot.mk (cubicP d) (C Z)-AdjoinRoot.mk (cubicP d) X)=_
    simp only [←map_add,←map_sub,←map_mul]
    congr 1
    simp only [quad,map_add,map_sub,map_mul,map_pow,map_ofNat]
    ring
  have HQ:of V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2-of c*(of Z-AdjoinRoot.root (cubicP d))∈(I.map of)^n:=by
    rw [HE]
    exact HH
  have HV:of U*(AdjoinRoot.root (cubicP d))^2∈(I.map of)^n:=
    Ideal.mul_mem_right _ _ Hu
  change of V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+of U*(AdjoinRoot.root (cubicP d))^2-of c*(of Z-AdjoinRoot.root (cubicP d))∈_
  rw [add_sub_right_comm]
  exact Ideal.add_mem _ HQ HV

#print axioms quad_mem_map
#print axioms actual_D2_approx
end D5D2DeepApprox
