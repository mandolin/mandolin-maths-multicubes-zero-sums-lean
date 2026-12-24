import D5SplitEval
namespace D5SplitFull
set_option maxHeartbeats 400000
open Polynomial QuadraticAlgebra D5NormCoeffExact D5NormDivisibility
open D5QuadraticCubicNorm D5SplitPhase D5SplitEval
variable {K:Type*}[Field K]

/-- The exact original W supplies both split cubic phases, with m=1.
    No separability of θ is needed in this branch. -/
theorem split_full (d U V c Z X Y j l:K)
    (h2:(2:K)≠0)(hV:V≠0)(hj:j^2= -U*V)(hj0:j≠0)(hc:c≠0)
    (hH:V*Y+j*X≠0)(hD:1+d^2*l^3≠0)(hl:l≠0)(hL:Z*d*l^2-1≠0)
    (hC:V*Y^2+U*X^2=c*(Z^3-d)):
    let D:=1+d^2*l^3
    let x:=c*V*(Z+d*l)/D
    let y:=c*V*(Z*d*l^2-1)/D
    let z:=c*V*(-Z*l-d*l^2)/D
    let r:=(1+x)/(2*V)
    let a:=y/(2*V)
    let e:=(l+z)/(2*V)
    let g:=(1-x)/(2*j)
    let b:=-y/(2*j)
    let s:=(l-z)/(2*j)
    let Lp:=D/(c*V*(V*Y+j*X))
    let Lm:=c*V*(V*Y+j*X)/D
    let T:=(Lp+Lm)/2
    let H:=(Lp-Lm)/(2*j)
    T^2+U*V*H^2=1 ∧ e*b-s*a≠0 ∧
      AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra K (-U*V) 0
      N (QuadraticAlgebra.C d:Q) ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩ =
        (QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*⟨T,H⟩:=by
  let D:=1+d^2*l^3
  let x:=c*V*(Z+d*l)/D
  let y:=c*V*(Z*d*l^2-1)/D
  let z:=c*V*(-Z*l-d*l^2)/D
  let r:=(1+x)/(2*V)
  let a:=y/(2*V)
  let e:=(l+z)/(2*V)
  let g:=(1-x)/(2*j)
  let b:= -y/(2*j)
  let s:=(l-z)/(2*j)
  let Lp:=D/(c*V*(V*Y+j*X))
  let Lm:=c*V*(V*Y+j*X)/D
  let T:=(Lp+Lm)/2
  let H:=(Lp-Lm)/(2*j)
  have hD':D≠0:=hD
  have hcvH:c*V*(V*Y+j*X)≠0:=mul_ne_zero (mul_ne_zero hc hV) hH
  have hLL:Lp*Lm=1:=by unfold Lp Lm;field_simp
  have hTp:T+j*H=Lp:=by unfold T H;field_simp;ring
  have hTm:T-j*H=Lm:=by unfold T H;field_simp;ring
  have hM:T^2+U*V*H^2=1:=by
    have HH:(T+j*H)*(T-j*H)=1:=by rw [hTp,hTm,hLL]
    linear_combination HH+H^2*hj
  have hy:y≠0:= div_ne_zero (mul_ne_zero (mul_ne_zero hc hV) hL) hD'
  have hDe:e*b-s*a≠0:=by
    have HH:=split_delta V j l y z h2 hV hj0
    change e*b-s*a= -(l*y)/(2*V*j) at HH
    rw [HH]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hl hy)) (mul_ne_zero (mul_ne_zero h2 hV) hj0)
  obtain ⟨hP,hNP,hNM⟩:=split_branch_components d c V Z l hD
  obtain ⟨hrp,hrm⟩:=split_read V j 1 x hV h2 hj0
  obtain ⟨hap,ham⟩:=split_read V j 0 y hV h2 hj0
  obtain ⟨hep,hem⟩:=split_read V j l z hV h2 hj0
  have hap':V*a+j*b=0:=by simpa only [a,b,zero_add,zero_sub,neg_div] using hap
  have ham':V*a-j*b=y:=by simpa only [a,b,zero_add,zero_sub,neg_div] using ham
  have hrp':V*r+j*g=1:=hrp
  have hrm':V*r-j*g=x:=hrm
  have hep':V*e+j*s=l:=hep
  have hem':V*e-j*s=z:=hem
  refine ⟨hM,hDe,?_,?_⟩
  · let of:=AdjoinRoot.of (cubicP d)
    let A:=AdjoinRoot.mk (cubicP d) (quad r a e)
    let B:=AdjoinRoot.mk (cubicP d) (quad g b s)
    have Hp:of V*A+of j*B=AdjoinRoot.mk (cubicP d) (quad 1 0 l):=by
      have Hpoly:C V*quad r a e+C j*quad g b s=quad (V*r+j*g) (V*a+j*b) (V*e+j*s):=by
        simp only [quad,map_add,map_mul];ring
      rw [hrp',hap',hep'] at Hpoly
      simpa only [A,B,of,map_add,map_mul,AdjoinRoot.mk_C] using congrArg (AdjoinRoot.mk (cubicP d)) Hpoly
    have Hm:of V*A-of j*B=AdjoinRoot.mk (cubicP d) (quad x y z):=by
      have Hpoly:C V*quad r a e-C j*quad g b s=quad (V*r-j*g) (V*a-j*b) (V*e-j*s):=by
        simp only [quad,map_add,map_sub,map_mul];ring
      rw [hrm',ham',hem'] at Hpoly
      simpa only [A,B,of,map_sub,map_mul,AdjoinRoot.mk_C] using congrArg (AdjoinRoot.mk (cubicP d)) Hpoly
    have Hj:(of j)^2= -(of U)*(of V):=by rw [←map_pow,hj,map_mul,map_neg]
    have HE:(of V*A+of j*B)*(of V*A-of j*B)=of V*(of V*A^2+of U*B^2):=by
      linear_combination -B^2*Hj
    rw [Hp,Hm,hP] at HE
    have Hu:IsUnit (of V):=(isUnit_iff_ne_zero.mpr hV).map of
    apply Hu.mul_left_cancel
    rw [←HE]
    simp only [map_mul]
    ring
  · let Q:=QuadraticAlgebra K (-U*V) 0
    let ep:=ev U V j hj
    let em:=ev U V (-j) (by rw [neg_sq,hj])
    apply two_evals_injective U V j hj h2 hj0
    · change ep _ = ep _
      rw [←N_map ep]
      simp only [ep,map_mul,ev_C]
      change N d (V*r+j*g) (V*a+j*b) (V*e+j*s) =
        c*V*(V*Y+j*X)*(T+j*H)
      rw [hrp',hap',hep',hTp,hNP]
      unfold Lp
      field_simp
      rfl
    · change em _ = em _
      rw [←N_map em]
      simp only [em,map_mul,ev_C]
      change N d (V*r+(-j)*g) (V*a+(-j)*b) (V*e+(-j)*s) =
        c*V*(V*Y+(-j)*X)*(T+(-j)*H)
      simp only [neg_mul,←sub_eq_add_neg]
      rw [hrm',ham',hem',hTm,hNM]
      have HH:(V*Y+j*X)*(V*Y-j*X)=c*V*(Z^3-d):=by
        linear_combination V*hC-X^2*hj
      change (c*V)^3*(Z^3-d)/D=c*V*(V*Y-j*X)*(c*V*(V*Y+j*X)/D)
      calc
        _=(c*V)^2*(c*V*(Z^3-d))/D:=by ring
        _=_:=by rw [←HH];ring

#print axioms split_full
end D5SplitFull
