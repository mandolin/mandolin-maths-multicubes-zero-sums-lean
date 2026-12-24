import D5PadicNonsplitOneBadFull
namespace D5PadicGeneralUnitAll
set_option maxHeartbeats 1000000
open Polynomial QuadraticAlgebra D5NormCoeffExact D5NormDivisibility
open D5PadicNonsplitOneBadFull D5PadicSplitNonunitFull D5PadicCubicUnitFull
open D5PadicSplitFull D5PadicSplitUnits
variable {p:ℕ}[Fact p.Prime]

theorem anisotropy_of_nonsplit {K:Type*}[Field K](A:K)
    (h:¬∃ j:K,j^2= -A):
    ∀ x y:K,x^2+A*y^2=0→x=0∧y=0:=by
  intro x y H
  by_cases hy:y=0
  · subst y
    simp at H
    exact ⟨H,rfl⟩
  · exfalso
    apply h
    refine ⟨x/y,?_⟩
    field_simp
    linear_combination H

/-- A true p-adic split root from the same prescribed finite root. -/
theorem padic_split_from_residue (U V:ℤ_[p])(h2:(2:ZMod p)≠0)
    (hU:PadicInt.toZMod U≠0)(hV:PadicInt.toZMod V≠0)
    (j0:ZMod p)(hj0:j0^2= -PadicInt.toZMod (U*V)):
    ∃ j:ℤ_[p],j^2= -U*V ∧ IsUnit j:=by
  obtain ⟨j',hj'⟩:=ZMod.ringHom_surjective PadicInt.toZMod j0
  have hJ:j0≠0:=by
    intro h
    rw [h,zero_pow (by decide),map_mul] at hj0
    exact mul_ne_zero hU hV (neg_eq_zero.mp hj0.symm)
  have hju:PadicInt.toZMod j'≠0:=by rw [hj'];exact hJ
  have h0:j'^2+U*V∈(IsLocalRing.maximalIdeal ℤ_[p])^1:=by
    rw [pow_one,←PadicInt.ker_toZMod,RingHom.mem_ker,map_add,map_pow,map_mul,hj',hj0,map_mul,neg_add_cancel]
  obtain ⟨j,hj,hu,_⟩:=padic_split_root_deep U V j' 1 (by decide) h0 h2 hju
  exact ⟨j,hj,hu⟩

theorem padic_general_UVd_units_all (d U c Z X Y:ℤ_[p])(V:ℤ_[p]ˣ)
    (hp:18<p)(h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)
    (hd:PadicInt.toZMod d≠0)(hU:PadicInt.toZMod U≠0)(hc:PadicInt.toZMod c≠0)
    (hC:(V:ℤ_[p])*Y^2+U*X^2=c*(Z^3-d)):
    ∃ r a e g b s T H m:ℤ_[p],m=T^2+U*(V:ℤ_[p])*H^2 ∧
      PadicInt.toZMod m≠0 ∧ PadicInt.toZMod (e*b-s*a)≠0 ∧
      AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
        AdjoinRoot.of (cubicP d) (c*m)*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-U*(V:ℤ_[p])) 0
      N (QuadraticAlgebra.C d:Q) ⟨(V:ℤ_[p])*r,g⟩ ⟨(V:ℤ_[p])*a,b⟩ ⟨(V:ℤ_[p])*e,s⟩=
        (QuadraticAlgebra.C (c*(V:ℤ_[p])):Q)*⟨(V:ℤ_[p])*Y,X⟩*(QuadraticAlgebra.C m:Q)*⟨T,H⟩:=by
  by_cases hB:(PadicInt.toZMod Z)^3-PadicInt.toZMod d≠0
  · exact padic_cubic_unit_full_phase d U c Z X Y V hp h2 h3 hd hU hc hB hC
  have hB':(PadicInt.toZMod Z)^3=PadicInt.toZMod d:=sub_eq_zero.mp (not_ne_iff.mp hB)
  by_cases hSplit:∃ j:ZMod p,j^2= -PadicInt.toZMod (U*(V:ℤ_[p]))
  · obtain ⟨j0,hj0⟩:=hSplit
    have hV0:PadicInt.toZMod (V:ℤ_[p])≠0:=isUnit_iff_ne_zero.mp ((Units.isUnit V).map PadicInt.toZMod)
    have hcu:IsUnit c:=unit_of_residue_ne_zero _ hc
    obtain ⟨j,hj,hju⟩:=padic_split_from_residue U (V:ℤ_[p]) h2 hU hV0 j0 hj0
    by_cases hH:PadicInt.toZMod ((V:ℤ_[p])*Y+j*X)=0
    · obtain ⟨r,a,e,g,b,s,T,H,hm,hD,hW,hN⟩:=padic_split_nonunit_full d U (V:ℤ_[p]) c Z X Y j h2 h3 (Units.isUnit V) hcu hd hj hju hB' hH hC
      refine ⟨r,a,e,g,b,s,T,H,1,hm.symm,by simp,isUnit_iff_ne_zero.mp (hD.map PadicInt.toZMod),?_,?_⟩
      · simpa only [mul_one] using hW
      · simpa only [QuadraticAlgebra.C_one,mul_one] using hN
    · obtain ⟨r,a,e,g,b,s,T,H,hm,hD,hW,hN⟩:=padic_split_full_phase d U (V:ℤ_[p]) c Z X Y j (by omega) h2 (Units.isUnit V) hj hju hcu (unit_of_residue_ne_zero _ hH) hC
      refine ⟨r,a,e,g,b,s,T,H,1,hm.symm,by simp,hD,?_,?_⟩
      · simpa only [mul_one] using hW
      · simpa only [QuadraticAlgebra.C_one,mul_one] using hN
  · exact padic_nonsplit_one_bad_full d U c Z X Y V hp h2 h3 hd hU hc hB' (anisotropy_of_nonsplit _ hSplit) hC

#print axioms anisotropy_of_nonsplit
#print axioms padic_split_from_residue
#print axioms padic_general_UVd_units_all
end D5PadicGeneralUnitAll
