import D5PadicGeneralUnitAll
namespace D5PadicDZeroSplit
set_option maxHeartbeats 1000000
open QuadraticAlgebra Polynomial D5NormCoeffExact D5NormDivisibility
open D5PadicGeneralUnitAll D5PadicSplitFull D5PadicSplitUnits
variable {K:Type*}[Field K]

theorem cubic_zero_split (u v:K)(hv:v≠0)(h:u^3+v^3=0):∃ j:K,j^2= -u*v:=by
  let t:= -u/v
  have ht:t^3=1:=by unfold t;field_simp;linear_combination -h
  refine ⟨v*t^2,?_⟩
  have htv:t*v= -u:=by unfold t;field_simp
  calc
    _=v^2*t^4:=by ring
    _=v^2*t:=by rw [show t^4=t^3*t by ring,ht,one_mul]
    _= -u*v:=by linear_combination v*htv

theorem split_nonzero_H (u v c z x y j:K)
    (h2:(2:K)≠0)(hv:v≠0)(hj:j≠0)(hc:c≠0)
    (hC:v*y^2+u*x^2=c*z^3)(hNot:¬(x=0∧y=0∧z=0)):
    v*y+j*x≠0∨v*y-j*x≠0:=by
  by_contra H
  push_neg at H
  obtain ⟨hp,hm⟩:=H
  have hx:(2*j)*x=0:=by linear_combination hp-hm
  have hy:(2*v)*y=0:=by linear_combination hp+hm
  have X:= (mul_eq_zero.mp hx).resolve_left (mul_ne_zero h2 hj)
  have Y:= (mul_eq_zero.mp hy).resolve_left (mul_ne_zero h2 hv)
  have HZ:c*z^3=0:=by simpa [X,Y] using hC.symm
  have hz:z=0:=by
    by_contra hn
    exact (pow_ne_zero 3 hn) ((mul_eq_zero.mp HZ).resolve_left hc)
  exact hNot ⟨X,Y,hz⟩

variable {p:ℕ}[Fact p.Prime]

theorem padic_general_UV_units_d_nonunit (d U c Z X Y:ℤ_[p])(V:ℤ_[p]ˣ)
    (hp:18<p)(h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)
    (hd:PadicInt.toZMod d=0)(hU:PadicInt.toZMod U≠0)(hc:PadicInt.toZMod c≠0)
    (hdExact:4*d= - (U^3+(V:ℤ_[p])^3))
    (hNot:¬(PadicInt.toZMod X=0∧PadicInt.toZMod Y=0∧PadicInt.toZMod Z=0))
    (hC:(V:ℤ_[p])*Y^2+U*X^2=c*(Z^3-d)):
    ∃ r a e g b s T H m:ℤ_[p],m=T^2+U*(V:ℤ_[p])*H^2 ∧
      PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e*b-s*a)≠0 ∧
      AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
        AdjoinRoot.of (cubicP d) (c*m)*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-U*(V:ℤ_[p])) 0
      N (QuadraticAlgebra.C d:Q) ⟨(V:ℤ_[p])*r,g⟩ ⟨(V:ℤ_[p])*a,b⟩ ⟨(V:ℤ_[p])*e,s⟩=
        (QuadraticAlgebra.C (c*(V:ℤ_[p])):Q)*⟨(V:ℤ_[p])*Y,X⟩*(QuadraticAlgebra.C m:Q)*⟨T,H⟩:=by
  let bar:ℤ_[p]→+*ZMod p:=PadicInt.toZMod
  have hV0:bar (V:ℤ_[p])≠0:=isUnit_iff_ne_zero.mp ((Units.isUnit V).map bar)
  have hcu:IsUnit c:=unit_of_residue_ne_zero _ hc
  have hD:bar U^3+bar (V:ℤ_[p])^3=0:=by
    have H:=congrArg bar hdExact
    simp only [map_mul,map_neg,map_add,map_pow,map_ofNat] at H
    rw [show bar d=0 from hd,mul_zero] at H
    exact neg_eq_zero.mp H.symm
  obtain ⟨j0,hj0⟩:=cubic_zero_split (bar U) (bar (V:ℤ_[p])) hV0 hD
  have hJ:j0^2= -bar (U*(V:ℤ_[p])):=by rw [map_mul,←neg_mul];exact hj0
  obtain ⟨j,hj,hju⟩:=padic_split_from_residue U (V:ℤ_[p]) h2 hU hV0 j0 hJ
  have hC':bar (V:ℤ_[p])*bar Y^2+bar U*bar X^2=bar c*bar Z^3:=by
    have H:=congrArg bar hC
    simp only [map_mul,map_add,map_sub,map_pow] at H
    rwa [show bar d=0 from hd,sub_zero] at H
  have hju0:bar j≠0:=isUnit_iff_ne_zero.mp (hju.map bar)
  have hHs:=split_nonzero_H (bar U) (bar (V:ℤ_[p])) (bar c) (bar Z) (bar X) (bar Y) (bar j) h2 hV0 hju0 hc hC' hNot
  have H:∃ j:ℤ_[p],j^2= -U*(V:ℤ_[p])∧IsUnit j∧IsUnit ((V:ℤ_[p])*Y+j*X):=by
    rcases hHs with hp|hm
    · exact ⟨j,hj,hju,unit_of_residue_ne_zero _ (by simpa only [map_add,map_mul] using hp)⟩
    · refine ⟨-j,by rw [neg_sq,hj],hju.neg,unit_of_residue_ne_zero _ ?_⟩
      change bar ((V:ℤ_[p])*Y+(-j)*X)≠0
      rw [map_add,map_mul,map_mul,map_neg,neg_mul,←sub_eq_add_neg]
      exact hm
  obtain ⟨j',hj',hju',hH⟩:=H
  obtain ⟨r,a,e,g,b,s,T,H,hm,hD,hW,hN⟩:=padic_split_full_phase d U (V:ℤ_[p]) c Z X Y j' (by omega) h2 (Units.isUnit V) hj' hju' hcu hH hC
  refine ⟨r,a,e,g,b,s,T,H,1,hm.symm,by simp,hD,?_,?_⟩
  · simpa only [mul_one] using hW
  · simpa only [QuadraticAlgebra.C_one,mul_one] using hN

/-- Whole actual §4(ii) branch for p>18, U,V,c units, actual d formula,
    and the real primitive local W guard. No condition on d or beta. -/
theorem padic_general_UV_units_complete (d U c Z X Y:ℤ_[p])(V:ℤ_[p]ˣ)
    (hp:18<p)(h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)
    (hU:PadicInt.toZMod U≠0)(hc:PadicInt.toZMod c≠0)
    (hdExact:4*d= - (U^3+(V:ℤ_[p])^3))
    (hNot:¬(PadicInt.toZMod X=0∧PadicInt.toZMod Y=0∧PadicInt.toZMod Z=0))
    (hC:(V:ℤ_[p])*Y^2+U*X^2=c*(Z^3-d)):
    ∃ r a e g b s T H m:ℤ_[p],m=T^2+U*(V:ℤ_[p])*H^2 ∧
      PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e*b-s*a)≠0 ∧
      AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
        AdjoinRoot.of (cubicP d) (c*m)*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-U*(V:ℤ_[p])) 0
      N (QuadraticAlgebra.C d:Q) ⟨(V:ℤ_[p])*r,g⟩ ⟨(V:ℤ_[p])*a,b⟩ ⟨(V:ℤ_[p])*e,s⟩=
        (QuadraticAlgebra.C (c*(V:ℤ_[p])):Q)*⟨(V:ℤ_[p])*Y,X⟩*(QuadraticAlgebra.C m:Q)*⟨T,H⟩:=by
  by_cases hd:PadicInt.toZMod d=0
  · exact padic_general_UV_units_d_nonunit d U c Z X Y V hp h2 h3 hd hU hc hdExact hNot hC
  · exact padic_general_UVd_units_all d U c Z X Y V hp h2 h3 hd hU hc hC

#print axioms cubic_zero_split
#print axioms split_nonzero_H
#print axioms padic_general_UV_units_d_nonunit
#print axioms padic_general_UV_units_complete
end D5PadicDZeroSplit
