import D5CRTAssemble
import D5CRTReadOriginal
import D5CRTResidueMatch
import D5CompProduct
import D5PadicCompNormPreserve
import D5PadicSplitNonunitFull
import D5PadicSuppliedEtaPhase
namespace D5PadicNonsplitOneBad
open Polynomial QuadraticAlgebra D5NormCoeffExact D5NormDivisibility
open D5CayleyDegree D5GeneralCubicRepr D5PadicCompNormPreserve D5PadicSplitNonunitFull
open D5CRTAssemble D5CRTReadOriginal D5CRTResidueMatch D5CompProduct D5CRTNormPhase
open D5PadicGeneralNorm D5PadicSuppliedEtaPhase
variable {p:ℕ}[Fact p.Prime]
set_option maxHeartbeats 3000000
open D5IntegralTransfer
variable {R:Type*}[CommRing R][Nontrivial R]

/-- Read actual normalized q coefficients back to original r,a,e and g,b,s.
    The same V is a unit; original coordinate order is retained. -/
theorem read_original_neg (U V c d Z:R)(hV:IsUnit V)
    (w0 w1 w2:QuadraticAlgebra R (-(U*V)) 0)
    (h0:w0*star w0+(QuadraticAlgebra.C d)*(w1*star w2+w2*star w1)=QuadraticAlgebra.C (c*V*Z))
    (h1:w0*star w1+w1*star w0+(QuadraticAlgebra.C d)*w2*star w2=QuadraticAlgebra.C (-(c*V)))
    (h2:w0*star w2+w1*star w1+w2*star w0=0):
    ∃ r a e g b s:R,w0=⟨V*r,g⟩ ∧ w1=⟨V*a,b⟩ ∧ w2=⟨V*e,s⟩ ∧
      AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
        AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
  let k:R:=((hV.unit⁻¹:Rˣ):R)
  have hk:V*k=1:=by
    calc
      _=(hV.unit:R)*k:=congrArg (fun z:R=>z*k) hV.unit_spec.symm
      _=1:=Units.mul_inv _
  let r:=k*w0.re
  let a:=k*w1.re
  let e:=k*w2.re
  let g:=w0.im
  let b:=w1.im
  let s:=w2.im
  have hw0:w0=⟨V*r,g⟩:=by ext <;> simp [r,g,←mul_assoc,hk]
  have hw1:w1=⟨V*a,b⟩:=by ext <;> simp [a,b,←mul_assoc,hk]
  have hw2:w2=⟨V*e,s⟩:=by ext <;> simp [e,s,←mul_assoc,hk]
  rw [hw0,hw1,hw2] at h0 h1 h2
  have H0:=congrArg QuadraticAlgebra.re h0
  have H1:=congrArg QuadraticAlgebra.re h1
  have H2:=congrArg QuadraticAlgebra.re h2
  simp only [re_mul,im_mul,re_star,im_star,re_add,im_add,re_C,im_C,re_zero,im_zero] at H0 H1 H2
  refine ⟨r,a,e,g,b,s,hw0,hw1,hw2,?_⟩
  apply norm_coeffs_to_quot
  · apply hV.mul_left_cancel
    linear_combination H0
  · apply hV.mul_left_cancel
    linear_combination H1
  · apply hV.mul_left_cancel
    linear_combination H2



/-- Original nonsplit bad-root local arithmetic. No division by H:
    choose its scalar unit norm multiplier, preserve the selected
    complement residue and then read the exact physical CRT coordinates. -/
theorem padic_nonsplit_one_bad_eta (d U c Z X Y:ℤ_[p])(V:ℤ_[p]ˣ)
    (hp:18<p)(h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)
    (hd:PadicInt.toZMod d≠0)(hU:PadicInt.toZMod U≠0)(hc:PadicInt.toZMod c≠0)
    (hB:(PadicInt.toZMod Z)^3=PadicInt.toZMod d)
    (hAn:∀ x y:ZMod p,x^2+PadicInt.toZMod (U*(V:ℤ_[p]))*y^2=0→x=0∧y=0)
    (hC:(V:ℤ_[p])*Y^2+U*X^2=c*(Z^3-d)):
    ∃ r a e g b s t h:ℤ_[p],t^2+U*(V:ℤ_[p])*h^2=1 ∧
      PadicInt.toZMod (e*b-s*a)≠0 ∧
      AdjoinRoot.of (cubicP d) (V:ℤ_[p])*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
        AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra ℤ_[p] (-(U*(V:ℤ_[p]))) 0
      N (QuadraticAlgebra.C d:Q) ⟨(V:ℤ_[p])*r,g⟩ ⟨(V:ℤ_[p])*a,b⟩ ⟨(V:ℤ_[p])*e,s⟩=
        (QuadraticAlgebra.C (c*(V:ℤ_[p])):Q)*⟨(V:ℤ_[p])*Y,X⟩*⟨t,h⟩:=by
  let bar:ℤ_[p]→+*ZMod p:=PadicInt.toZMod
  let A:=U*(V:ℤ_[p])
  let C0:=c*(V:ℤ_[p])
  let Q:=QuadraticAlgebra ℤ_[p] (-A) 0
  let H:Q:=⟨(V:ℤ_[p])*Y,X⟩
  have hV0:bar (V:ℤ_[p])≠0:=isUnit_iff_ne_zero.mp ((Units.isUnit V).map bar)
  have hA0:bar A≠0:=by unfold A;rw [map_mul];exact mul_ne_zero hU hV0
  have hC0:bar C0≠0:=by unfold C0;rw [map_mul];exact mul_ne_zero hc hV0
  have hCu:IsUnit C0:=D5PadicSplitUnits.unit_of_residue_ne_zero _ hC0
  obtain ⟨α,hα,hαZ,hαu,hQ⟩:=padic_bad_root d Z hd h3 hB
  have hα0:bar α≠0:=by intro h;apply hd;rw [←hα,map_pow,h,zero_pow (by decide)]
  have Hnorm:QuadraticAlgebra.norm H=C0*(Z^3-α^3):=by
    rw [←hα] at hC
    dsimp [H,C0,A]
    rw [QuadraticAlgebra.norm_def]
    change ((V:ℤ_[p])*Y)*((V:ℤ_[p])*Y)+0*((V:ℤ_[p])*Y)*X-(-(U*(V:ℤ_[p])))*X*X=_
    linear_combination (V:ℤ_[p])*hC
  have Hbar:bar H.re=0 ∧ bar H.im=0:=by
    apply hAn
    have hh:=congrArg bar Hnorm
    simp only [QuadraticAlgebra.norm_def,map_add,map_mul,map_sub,map_pow,map_zero,map_neg,hαZ,sub_self,mul_zero] at hh
    have hz:bar α=bar Z:=hαZ
    rw [hz,sub_self,mul_zero] at hh
    dsimp [H,A] at hh ⊢
    linear_combination hh
  have hcard:18<Fintype.card (ZMod p):=by rw [ZMod.card];exact hp
  obtain ⟨R0,S0,hD,hr0,hs0,N0,N1,N2⟩:=residue_one_bad_delta (bar α) (bar A) (bar C0) hα0 hA0 hC0 h2 h3 hAn hcard
  obtain ⟨P0,P1⟩:=comp_project (bar α) (bar A) (bar C0) R0 S0 N0 N1 N2
  let r0:=R0.r-(bar α)^2*R0.e
  let a0:=R0.a-bar α*R0.e
  let s0:=S0.r-(bar α)^2*S0.e
  let b0:=S0.a-bar α*S0.e
  obtain ⟨r1,a1,s1,b1,hN0,hN1,hr1,ha1,hs1,hb1⟩:=preserve α A C0 Z r0 a0 s0 b0 hα0 h3 h2 hαZ.symm hC0
    (by rw [←hαZ];exact P0) P1
  let q:=Z^2+α*Z+α^2
  let k:ℤ_[p]:=((hQ.unit⁻¹:ℤ_[p]ˣ):ℤ_[p])
  have hk:k*q=1:=by calc
    _=k*(hQ.unit:ℤ_[p]):=congrArg (fun z:ℤ_[p]=>k*z) hQ.unit_spec.symm
    _=1:=Units.inv_mul _
  obtain ⟨t1,t2,ht⟩:=padic_scalar_unit_norm A k hA0 (Units.isUnit _) h2
  let t0:Q:=⟨t1,t2⟩
  let x:Q:=⟨r1,s1⟩
  let y:Q:=⟨a1,b1⟩
  have htn:QuadraticAlgebra.norm t0*q=1:=by
    have hh:QuadraticAlgebra.norm t0=k:=by rw [QuadraticAlgebra.norm_def];dsimp [t0];linear_combination ht
    rw [hh,hk]
  obtain ⟨N0',N1'⟩:=comp_product A α C0 Z r1 a1 s1 b1 hN0 hN1
  have N2':QuadraticAlgebra.norm (D5CRTNormPhase.N2 (QuadraticAlgebra.C α) x y)=C0^2*q:=
    comp_phase_norm A α C0 Z r1 a1 s1 b1 hN0 hN1
  obtain ⟨w0,w1,w2,η,he,hx,hy,h0,h1,h2',hEta,hN⟩:=assemble A α C0 Z H t0 x y hαu hCu Hnorm htn N0' N1' N2'
  -- recover both exact prescribed residue triples from the actual w
  have eRe:bar (w0.re+α*w1.re+α^2*w2.re)=0:=by
    have E:=congrArg QuadraticAlgebra.re he
    simp only [re_add,re_mul,im_mul,re_C,im_C,pow_two,zero_mul,mul_zero,zero_add,add_zero] at E
    have E':w0.re+α*w1.re+α^2*w2.re=H.re*t0.re-A*H.im*t0.im:=by linear_combination E
    rw [E']
    calc
      _=bar H.re*bar t0.re-bar A*bar H.im*bar t0.im:=by simp only [map_sub,map_mul]
      _=0:=by rw [Hbar.1,Hbar.2];ring
  have eIm:bar (w0.im+α*w1.im+α^2*w2.im)=0:=by
    have E:=congrArg QuadraticAlgebra.im he
    simp only [im_add,im_mul,re_mul,re_C,im_C,pow_two,zero_mul,mul_zero,zero_add,add_zero] at E
    have E':w0.im+α*w1.im+α^2*w2.im=H.re*t0.im+H.im*t0.re:=by linear_combination E
    rw [E']
    calc
      _=bar H.re*bar t0.im+bar H.im*bar t0.re:=by simp only [map_add,map_mul]
      _=0:=by rw [Hbar.1,Hbar.2];ring
  have xRe:bar (w0.re-α^2*w2.re)=r0:=by
    have E:=congrArg QuadraticAlgebra.re hx
    simp only [re_sub,re_mul,im_mul,re_C,im_C,pow_two,zero_mul,mul_zero,zero_add,add_zero] at E
    have E':w0.re-α^2*w2.re=r1:=by change _=x.re at E;linear_combination E
    rw [E',hr1]
  have xIm:bar (w0.im-α^2*w2.im)=s0:=by
    have E:=congrArg QuadraticAlgebra.im hx
    simp only [im_sub,im_mul,re_mul,re_C,im_C,pow_two,zero_mul,mul_zero,zero_add,add_zero] at E
    have E':w0.im-α^2*w2.im=s1:=by change _=x.im at E;linear_combination E
    rw [E',hs1]
  have yRe:bar (w1.re-α*w2.re)=a0:=by
    have E:=congrArg QuadraticAlgebra.re hy
    simp only [re_sub,re_mul,re_C,im_C,zero_mul,mul_zero,zero_add,add_zero] at E
    have E':w1.re-α*w2.re=a1:=by change _=y.re at E;linear_combination E
    rw [E',ha1]
  have yIm:bar (w1.im-α*w2.im)=b0:=by
    have E:=congrArg QuadraticAlgebra.im hy
    simp only [im_sub,im_mul,re_C,im_C,zero_mul,mul_zero,zero_add,add_zero] at E
    have E':w1.im-α*w2.im=b1:=by change _=y.im at E;linear_combination E
    rw [E',hb1]
  obtain ⟨_,mR1,mR2⟩:=match_three bar α w0.re w1.re w2.re R0.r R0.a R0.e hα0 h3 eRe xRe yRe hr0
  obtain ⟨_,mS1,mS2⟩:=match_three bar α w0.im w1.im w2.im S0.r S0.a S0.e hα0 h3 eIm xIm yIm hs0
  subst d
  obtain ⟨r,a,e,g,b,s,hw0,hw1,hw2,hW⟩ :=read_original_neg U (V:ℤ_[p]) c (α^3) Z (Units.isUnit V) w0 w1 w2 h0 h1 h2'
  rw [hw0,hw1,hw2] at hN
  rw [hw1] at mR1 mS1
  rw [hw2] at mR2 mS2
  have hDel:bar (e*b-s*a)≠0:=delta_transfer bar (V:ℤ_[p]) r a e g b s R0.a R0.e S0.a S0.e mR1 mR2 mS1 mS2 hD
  refine ⟨r,a,e,g,b,s,η.re,η.im,?_,hDel,hW,?_⟩
  · rw [QuadraticAlgebra.norm_def] at hEta
    dsimp [A] at hEta
    linear_combination hEta
  · have he:η=(⟨η.re,η.im⟩:Q):=by ext <;> rfl
    exact hN

#print axioms padic_nonsplit_one_bad_eta
end D5PadicNonsplitOneBad
