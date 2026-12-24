import D5CubicSplitStrong
namespace D5CubicSplitBridge
open QuadraticAlgebra Polynomial D5IntegralTransfer D5NormDivisibility D5NormCoeffExact
open D5QuadraticCubicNorm D5CubicSplitStrong
variable {R:Type*}[CommRing R][Nontrivial R]

noncomputable def ev (U V j:R)(hj:j^2= -U*V):QuadraticAlgebra R (-U*V) 0→+*R where
  toFun q:=q.re+j*q.im
  map_one':=by simp
  map_zero':=by simp
  map_add' x y:=by simp [re_add,im_add];ring
  map_mul' x y:=by simp only [re_mul,im_mul,zero_mul,add_zero];linear_combination -x.im*y.im*hj

theorem ev_apply (U V j:R)(hj:j^2= -U*V)(x y:R):
    ev U V j hj ⟨x,y⟩=x+j*y:=rfl

theorem ev_C (U V j:R)(hj:j^2= -U*V)(x:R):
    ev U V j hj (QuadraticAlgebra.C x)=x:=by change x+j*0=x;ring

theorem two_evals (U V j:R)(hj:j^2= -U*V)(h2:IsUnit (2:R))(hjU:IsUnit j)
    (A B:QuadraticAlgebra R (-U*V) 0)
    (hp:ev U V j hj A=ev U V j hj B)
    (hm:ev U V (-j) (by rw [neg_sq,hj]) A=ev U V (-j) (by rw [neg_sq,hj]) B):A=B:=by
  change A.re+j*A.im=B.re+j*B.im at hp
  change A.re+(-j)*A.im=B.re+(-j)*B.im at hm
  ext
  · apply h2.mul_left_cancel
    linear_combination hp+hm
  · apply (h2.mul hjU).mul_left_cancel
    linear_combination hp-hm

/-- Integral split coordinates use inverses solely of 2, j, V. -/
theorem read (V j x y:R)(h2:IsUnit (2:R))(hV:IsUnit V)(hj:IsUnit j):
    ∃ r g:R,V*r+j*g=x ∧ V*r-j*g=y:=by
  let k:=((h2.unit⁻¹:Rˣ):R)
  let v:=((hV.unit⁻¹:Rˣ):R)
  let w:=((hj.unit⁻¹:Rˣ):R)
  have hk:k*2=1:=by calc
    _=k*(h2.unit:R):=congrArg (fun z:R=>k*z) h2.unit_spec.symm
    _=1:=Units.inv_mul _
  have hv:v*V=1:=by calc
    _=v*(hV.unit:R):=congrArg (fun z:R=>v*z) hV.unit_spec.symm
    _=1:=Units.inv_mul _
  have hw:w*j=1:=by calc
    _=w*(hj.unit:R):=congrArg (fun z:R=>w*z) hj.unit_spec.symm
    _=1:=Units.inv_mul _
  refine ⟨k*v*(x+y),k*w*(x-y),?_,?_⟩
  · calc
      _=k*(v*V)*(x+y)+k*(w*j)*(x-y):=by ring
      _=x:=by rw [hv,hw];linear_combination x*hk
  · calc
      _=k*(v*V)*(x+y)-k*(w*j)*(x-y):=by ring
      _=y:=by rw [hv,hw];linear_combination y*hk

/-- Exact original split arithmetic when both H± may be nonunits.
    Norm-one phase is explicitly η+=C⁻¹, η−=C. No H inverse. -/
theorem split_nonunit_bridge (α U V c Z X Y j:R)
    (h2:IsUnit (2:R))(hV:IsUnit V)(hc:IsUnit c)(hjU:IsUnit j)(hj:j^2= -U*V)
    (hα:IsUnit (3*α^2))(hQ:IsUnit (Z^2+α*Z+α^2))
    (hHp:IsUnit (V*Y+j*X-1))
    (hC:V*Y^2+U*X^2=c*(Z^3-α^3)):
    ∃ r a e g b s t h:R, t^2+U*V*h^2=1 ∧ IsUnit (e*b-s*a) ∧
      AdjoinRoot.of (cubicP (α^3)) V*(AdjoinRoot.mk (cubicP (α^3)) (quad r a e))^2+
      AdjoinRoot.of (cubicP (α^3)) U*(AdjoinRoot.mk (cubicP (α^3)) (quad g b s))^2=
        AdjoinRoot.of (cubicP (α^3)) c*(AdjoinRoot.of (cubicP (α^3)) Z-AdjoinRoot.root (cubicP (α^3))) ∧
      let Q:=QuadraticAlgebra R (-U*V) 0
      N (QuadraticAlgebra.C (α^3):Q) ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩=
        (QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*⟨t,h⟩:=by
  let C0:=c*V
  let hp:=V*Y+j*X
  let hm:=V*Y-j*X
  have hH:hp*hm=C0*(Z^3-α^3):=by dsimp [hp,hm,C0];linear_combination V*hC-X^2*hj
  obtain ⟨p0,p1,p2,m0,m1,m2,h0,h1,h2',hNP,hNM,hDelta,hE⟩:=split_original_norm_pair_delta α Z C0 hp hm hα hQ hH
  obtain ⟨r,g,hrp,hrm⟩:=read V j p0 m0 h2 hV hjU
  obtain ⟨a,b,hap,ham⟩:=read V j p1 m1 h2 hV hjU
  obtain ⟨e,s,hep,hem⟩:=read V j p2 m2 h2 hV hjU
  let hu: IsUnit C0:=hc.mul hV
  let k:=((hu.unit⁻¹:Rˣ):R)
  have hk:k*C0=1:=by
    calc
      _=k*(hu.unit:R):=congrArg (fun z:R=>k*z) hu.unit_spec.symm
      _=1:=Units.inv_mul _
  obtain ⟨t,h,htp,htm⟩:=read 1 j k C0 h2 isUnit_one hjU
  simp only [one_mul] at htp htm
  refine ⟨r,a,e,g,b,s,t,h,?_,?_,?_,?_⟩
  · have H:(t+j*h)*(t-j*h)=1:=by rw [htp,htm,hk]
    linear_combination H+h^2*hj
  · have HE:IsUnit p2:=isUnit_of_mul_isUnit_right (by rw [hE];exact hHp)
    have HH:(2*V*j)*(e*b-s*a)=C0*p2:=by
      rw [←hap,←hem,←hep,←ham] at hDelta
      linear_combination hDelta+C0*hep
    have Hunit:IsUnit ((2*V*j)*(e*b-s*a)):=by rw [HH];exact hu.mul HE
    exact isUnit_of_mul_isUnit_right Hunit
  · apply norm_coeffs_to_quot
    · apply hV.mul_left_cancel
      rw [←hrp,←hrm,←hap,←ham,←hep,←hem] at h0
      dsimp [C0] at h0
      linear_combination h0+(g^2+2*α^3*b*s)*hj
    · apply hV.mul_left_cancel
      rw [←hrp,←hrm,←hap,←ham,←hep,←hem] at h1
      dsimp [C0] at h1
      linear_combination h1+(2*g*b+α^3*s^2)*hj
    · apply hV.mul_left_cancel
      rw [←hrp,←hrm,←hap,←ham,←hep,←hem] at h2'
      linear_combination h2'+(b^2+2*g*s)*hj
  · apply two_evals U V j hj h2 hjU
    · let ep:=ev U V j hj
      change ep _=ep _
      rw [←N_map ep]
      simp only [ep,map_mul,ev_apply,ev_C]
      change N (α^3) (V*r+j*g) (V*a+j*b) (V*e+j*s)=C0*hp*(t+j*h)
      rw [hrp,hap,hep,hNP,htp]
      linear_combination -hp*hk
    · let em:=ev U V (-j) (by rw [neg_sq,hj])
      change em _=em _
      rw [←N_map em]
      simp only [em,map_mul,ev_apply,ev_C,neg_mul,←sub_eq_add_neg]
      change N (α^3) (V*r-j*g) (V*a-j*b) (V*e-j*s)=C0*hm*(t-j*h)
      rw [hrm,ham,hem,hNM,htm]
      ring

#print axioms split_nonunit_bridge
end D5CubicSplitBridge
