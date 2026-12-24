import D5PadicFullVPhase
namespace D5D2ExactResidue
open D5NormDivisibility D5NormCoeffExact Polynomial
variable {R:Type*}[CommRing R][Nontrivial R]

/-- The prescribed D2' root and its cubic norm in ANY residual ring,
    including Z/p^e Z. No field or irreducibility requirement. -/
theorem actual_D2_coeffs (d V Z c i3 iV:R)
    (h3:3*i3=1)(hV:V*iV=1)(hd:4*d+V^3=0)
    (hc:3*c+4=0)(hZ:Z= -V):
    let r:=2*i3
    let a:=4*i3*iV
    let e:= -4*i3*iV^2
    V*(r^2+2*d*a*e)=c*Z ∧
    V*(2*r*a+d*e^2)= -c ∧
    V*(a^2+2*r*e)=0 ∧ N d r a e=c:=by
  have I3:V^3*iV^3=1:=by rw [←mul_pow,hV,one_pow]
  have D:4*d*iV^3= -1:=by linear_combination iV^3*hd-I3
  have C:c= -4*i3:=by linear_combination i3*hc-c*h3
  have T:3*i3^2=i3:=by linear_combination i3*h3
  have S:9*i3^3=i3:=by linear_combination (3*i3^2+i3)*h3
  simp only [C,hZ]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (-8*V*i3^2)*D+4*V*T
  · linear_combination (4*i3^2)*D+(16*i3^2+4*i3^2*(4*d*iV^3))*hV+4*T
  · ring
  · unfold N
    linear_combination (40*i3^3-4*i3^3*(4*d*iV^3-1))*D-4*S

/-- Prescribed root in the genuine cubic quotient, and its exact norm. -/
theorem actual_D2_root (d V Z c i3 iV:R)
    (h3:3*i3=1)(hV:V*iV=1)(hd:4*d+V^3=0)
    (hc:3*c+4=0)(hZ:Z= -V):
    let r:=2*i3
    let a:=4*i3*iV
    let e:= -4*i3*iV^2
    AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d))
      ∧ N d r a e=c :=by
  let r:=2*i3
  let a:=4*i3*iV
  let e:= -4*i3*iV^2
  obtain ⟨h0,h1,h2,hN⟩:=actual_D2_coeffs d V Z c i3 iV h3 hV hd hc hZ
  change _ ∧ N d r a e=c
  refine ⟨?_,hN⟩
  rw [mk_quad_square]
  change AdjoinRoot.mk (cubicP d) (C V)*_=
    AdjoinRoot.mk (cubicP d) (C c)*(AdjoinRoot.mk (cubicP d) (C Z)-AdjoinRoot.mk (cubicP d) X)
  simp only [←map_mul,←map_sub]
  congr 1
  change C V * quad (r^2+2*d*a*e) (2*r*a+d*e^2) (a^2+2*r*e)=C c*(C Z-X)
  have hL:C V*quad (r^2+2*d*a*e) (2*r*a+d*e^2) (a^2+2*r*e)=
      quad (V*(r^2+2*d*a*e)) (V*(2*r*a+d*e^2)) (V*(a^2+2*r*e)):=by
    simp only [quad,map_add,map_mul,map_pow,map_ofNat]
    ring
  rw [hL,h0,h1,h2]
  simp only [quad,map_mul,map_zero,map_neg,zero_mul,add_zero]
  ring

#print axioms actual_D2_coeffs
#print axioms actual_D2_root
end D5D2ExactResidue
