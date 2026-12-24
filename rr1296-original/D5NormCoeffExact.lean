import D5ActualEtaNorm
namespace D5NormCoeffExact
open Polynomial D5ActualPadicNorm
variable {R:Type*}[CommRing R][Nontrivial R]

noncomputable def cubicP (d:R):Polynomial R:=X^3-C d
noncomputable def quad (r a e:R):Polynomial R:=C r+C a*X+C e*X^2

theorem mk_quad_square (d r a e:R):
    (AdjoinRoot.mk (cubicP d) (quad r a e))^2=
      AdjoinRoot.mk (cubicP d) (quad (r^2+2*d*a*e) (2*r*a+d*e^2) (a^2+2*r*e)) :=by
  rw [←map_pow,AdjoinRoot.mk_eq_mk]
  refine ⟨C (2*a*e)+C (e^2)*X,?_⟩
  unfold cubicP quad
  simp only [map_add,map_mul,map_pow,map_ofNat]
  ring

theorem mk_quad_inj (d r a e x y z:R)
    (h:AdjoinRoot.mk (cubicP d) (quad r a e)=AdjoinRoot.mk (cubicP d) (quad x y z)):
    r=x ∧ a=y ∧ e=z:=by
  let g:=quad r a e-quad x y z
  have H:AdjoinRoot.mk (cubicP d) g=0:=by simp only [g,map_sub,h,sub_self]
  have hd:g.natDegree≤2:=by unfold g quad; compute_degree!
  have hD:(cubicP d).natDegree=3:=by unfold cubicP; compute_degree!
  have hm:(cubicP d).Monic:=monic_X_pow_sub_C d (by decide)
  have hg:g=0:=by
    by_contra hh
    exact (AdjoinRoot.mk_ne_zero_of_natDegree_lt hm hh (hD ▸ Nat.lt_of_le_of_lt hd (by decide))) H
  have HE:quad r a e=quad x y z:=sub_eq_zero.mp hg
  have H0:=congrArg (fun f:Polynomial R=>f.coeff 0) HE
  have H1:=congrArg (fun f:Polynomial R=>f.coeff 1) HE
  have H2:=congrArg (fun f:Polynomial R=>f.coeff 2) HE
  exact ⟨by simpa [quad,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] using H0,
    by simpa [quad,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] using H1,
    by simpa [quad,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] using H2⟩

/-- Exact actual coefficient extraction in the original cubic quotient.
    No chosen split field and no guessed coefficients. -/
theorem actual_norm_coeffs (d V U c Z r a e g b s:R)
    (H:AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d))):
    V*r^2+U*g^2+2*d*(V*a*e+U*b*s)=c*Z ∧
    2*(V*r*a+U*g*b)+d*(V*e^2+U*s^2)= -c ∧
    V*a^2+U*b^2+2*(V*r*e+U*g*s)=0:=by
  rw [mk_quad_square,mk_quad_square] at H
  change AdjoinRoot.mk (cubicP d) (C V)*_+AdjoinRoot.mk (cubicP d) (C U)*_=
    AdjoinRoot.mk (cubicP d) (C c)*(AdjoinRoot.mk (cubicP d) (C Z)-AdjoinRoot.mk (cubicP d) X) at H
  simp only [←map_mul,←map_add,←map_sub] at H
  have hL: C V*quad (r^2+2*d*a*e) (2*r*a+d*e^2) (a^2+2*r*e)+
      C U*quad (g^2+2*d*b*s) (2*g*b+d*s^2) (b^2+2*g*s)=
      quad (V*r^2+U*g^2+2*d*(V*a*e+U*b*s))
      (2*(V*r*a+U*g*b)+d*(V*e^2+U*s^2))
      (V*a^2+U*b^2+2*(V*r*e+U*g*s)):=by
    simp only [quad,map_mul,map_sub,map_add,map_pow,map_ofNat]
    ring
  have hR:C c*(C Z-X)=quad (c*Z) (-c) 0:=by
    simp only [quad,map_mul,map_neg,map_zero,zero_mul,add_zero]
    ring
  rw [hL,hR] at H
  exact mk_quad_inj _ _ _ _ _ _ _ H

#print axioms mk_quad_square
#print axioms mk_quad_inj
#print axioms actual_norm_coeffs
end D5NormCoeffExact
