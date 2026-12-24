import D5IntegralTransfer
import D5PadicSplitUnits
namespace D5SplitIntegralFull
set_option maxHeartbeats 400000
open Polynomial QuadraticAlgebra D5NormCoeffExact D5NormDivisibility D5IntegralTransfer
open D5SplitFull D5SplitPhase
variable {R K:Type*}[CommRing R][Nontrivial R][Field K]

/-- Actual original integral split branch, using only inverses of true
    units. A field embedding verifies identities, then coefficientwise
    injectivity returns exactly the original integral quotient. -/
theorem split_integral_full (i:R→+*K)(hi:Function.Injective i)(d U V c Z X Y j l:R)
    (h2:IsUnit (2:R))(hV:IsUnit V)(hj:j^2= -U*V)(hjU:IsUnit j)(hc:IsUnit c)
    (hH:IsUnit (V*Y+j*X))(hD:IsUnit (1+d^2*l^3))(hl:IsUnit l)(hL:IsUnit (Z*d*l^2-1))
    (hC:V*Y^2+U*X^2=c*(Z^3-d)):
    ∃ r a e g b s T H:R,T^2+U*V*H^2=1 ∧ IsUnit (e*b-s*a) ∧
      AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
      AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)) ∧
      let Q:=QuadraticAlgebra R (-U*V) 0
      N (QuadraticAlgebra.C d:Q) ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩ =
        (QuadraticAlgebra.C (c*V):Q)*⟨V*Y,X⟩*⟨T,H⟩ :=by
  let D:=1+d^2*l^3
  let x:=divUnit (c*V*(Z+d*l)) D hD
  let y:=divUnit (c*V*(Z*d*l^2-1)) D hD
  let z:=divUnit (c*V*(-Z*l-d*l^2)) D hD
  let V2:=h2.mul hV
  let j2:=h2.mul hjU
  let HcV:=(hc.mul hV).mul hH
  let r:=divUnit (1+x) (2*V) V2
  let a:=divUnit y (2*V) V2
  let e:=divUnit (l+z) (2*V) V2
  let g:=divUnit (1-x) (2*j) j2
  let b:=divUnit (-y) (2*j) j2
  let s:=divUnit (l-z) (2*j) j2
  let Lp:=divUnit D (c*V*(V*Y+j*X)) HcV
  let Lm:=divUnit (c*V*(V*Y+j*X)) D hD
  let T:=divUnit (Lp+Lm) 2 h2
  let H:=divUnit (Lp-Lm) (2*j) j2
  have h2':(2:K)≠0:=by simpa only [map_ofNat] using isUnit_iff_ne_zero.mp (h2.map i)
  have hV':i V≠0:=isUnit_iff_ne_zero.mp (hV.map i)
  have hj':(i j)^2= -(i U)*(i V):=by simpa only [map_pow,map_mul,map_neg] using congrArg i hj
  have hj0':i j≠0:=isUnit_iff_ne_zero.mp (hjU.map i)
  have hc':i c≠0:=isUnit_iff_ne_zero.mp (hc.map i)
  have hH':i V*i Y+i j*i X≠0:=by simpa only [map_mul,map_add] using isUnit_iff_ne_zero.mp (hH.map i)
  have hD':1+(i d)^2*(i l)^3≠0:=by simpa only [map_add,map_mul,map_one,map_pow] using isUnit_iff_ne_zero.mp (hD.map i)
  have hl':i l≠0:=isUnit_iff_ne_zero.mp (hl.map i)
  have hL':i Z*i d*(i l)^2-1≠0:=by simpa only [map_sub,map_mul,map_one,map_pow] using isUnit_iff_ne_zero.mp (hL.map i)
  have hC':i V*(i Y)^2+i U*(i X)^2=i c*((i Z)^3-i d):=by simpa only [map_add,map_sub,map_mul,map_pow] using congrArg i hC
  have HF:=split_full (i d) (i U) (i V) (i c) (i Z) (i X) (i Y) (i j) (i l)
    h2' hV' hj' hj0' hc' hH' hD' hl' hL' hC'
  have hF: (i T)^2+(i U)*(i V)*(i H)^2=1 ∧ (i e)*(i b)-(i s)*(i a)≠0 ∧
      AdjoinRoot.of (cubicP (i d)) (i V)*(AdjoinRoot.mk (cubicP (i d)) (quad (i r) (i a) (i e)))^2+
      AdjoinRoot.of (cubicP (i d)) (i U)*(AdjoinRoot.mk (cubicP (i d)) (quad (i g) (i b) (i s)))^2=
      AdjoinRoot.of (cubicP (i d)) (i c)*(AdjoinRoot.of (cubicP (i d)) (i Z)-AdjoinRoot.root (cubicP (i d))) ∧
      let Q:=QuadraticAlgebra K (-(i U)*(i V)) 0
      N (QuadraticAlgebra.C (i d):Q) ⟨(i V)*(i r),i g⟩ ⟨(i V)*(i a),i b⟩ ⟨(i V)*(i e),i s⟩=
        (QuadraticAlgebra.C ((i c)*(i V)):Q)*⟨(i V)*(i Y),i X⟩*⟨i T,i H⟩:=by
    simpa only [T,H,Lp,Lm,r,a,e,g,b,s,x,y,z,D,map_divUnit,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat] using HF
  obtain ⟨hM,hDe,hW,hN⟩:=hF
  have hMF:T^2+U*V*H^2=1:=by apply hi;simpa only [map_add,map_mul,map_pow,map_one] using hM
  let Dlt:=divUnit (-(l*y)) (2*V*j) (V2.mul hjU)
  have HDlt:e*b-s*a=Dlt:=by
    apply hi
    have HH:=split_delta (i V) (i j) (i l) (i y) (i z) h2' hV' hj0'
    simpa only [Dlt,e,b,s,a,map_divUnit,map_neg,map_sub,map_add,map_mul,map_ofNat] using HH
  have hYu:IsUnit y:=by
    unfold y divUnit
    exact ((hc.mul hV).mul hL).mul (Units.isUnit _)
  have Hunit:IsUnit Dlt:=by
    unfold Dlt divUnit
    exact ((hl.mul hYu).neg).mul (Units.isUnit _)
  refine ⟨r,a,e,g,b,s,T,H,hMF,by rw [HDlt]; exact Hunit,?_,?_⟩
  · exact lift_norm_integral i hi d V U c Z r a e g b s hW
  · exact lift_cubic_phase_integral i hi d U V c X Y r a e g b s T H hN

#print axioms split_integral_full
end D5SplitIntegralFull
