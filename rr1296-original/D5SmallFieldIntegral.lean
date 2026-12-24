import D5FieldPhaseDelta
import D5GlobalPhaseExact
import D5PadicIntegralize
namespace D5SmallFieldIntegral
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5NormCoeffExact D5OuterLocalBridge
open D5CayleyDegree D5CayleyActual D5FieldPhaseDelta D5GlobalPhaseExact D5PadicIntegralize D5ActualGuard
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
set_option maxHeartbeats 1000000

/-- At every p, including 2 and 3, actual supplied beta-norm data
    produce one local phase witness with all eight f,g,T,H coordinates
    integral and with m,Delta finite (nonzero). This does not claim the
    uniform bound of §5, nor units at small primes. -/
theorem field_phase_integral (d U V c Z X Y:KP)
    (hd:d≠0)(hU:U≠0)(hV:V≠0)(hc:c≠0)(hZ:Z^3-d≠0)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (wstar:Six d (U*V))(hBase:wstar*star wstar=beta d (U*V) (c*V) Z):
    ∃ r a e g b s T H:ZP,
      let W:=localW d U V (r:KP) (a:KP) (e:KP) (g:KP) (b:KP) (s:KP)
      let L:=lambda U V (T:KP) (H:KP)
      let H0:Q (U*V):=QuadraticAlgebra.C (c*V)*⟨V*Y,X⟩
      IsUnit L ∧ ((e:KP)*(b:KP)-(s:KP)*(a:KP))≠0 ∧
      W*star W=(scalar d (U*V) L*star (scalar d (U*V) L))*beta d (U*V) (c*V) Z ∧
      sixNorm d (U*V) W=(L*star L)*L*H0:=by
  let A:=U*V
  let C0:=c*V
  let Hbase:Q A:=⟨V*Y,X⟩
  have hH:QuadraticAlgebra.norm Hbase=C0*(Z^3-d):=by
    rw [QuadraticAlgebra.norm_def]
    simp only [Hbase,A,C0,zero_mul,add_zero]
    linear_combination V*hC
  obtain ⟨r,s,L,hL,hDelta,hW,hN⟩:=field_phase_delta d A C0 Z hd (mul_ne_zero hU hV) (mul_ne_zero hc hV) hZ Hbase hH wstar hBase
  let x:Fin 8→KP:=![r.r/V,r.a/V,r.e/V,s.r,s.a,s.e,L.re,L.im]
  obtain ⟨n,hx⟩:=integralize_fin x
  let P:KP:=(p:KP)^n
  have hP:P≠0:=pow_ne_zero _ (NeZero.ne _)
  let y:Fin 8→ZP:=fun i=>⟨P*x i,hx i⟩
  let W':=localW d U V (y 0:KP) (y 1:KP) (y 2:KP) (y 3:KP) (y 4:KP) (y 5:KP)
  let L':=lambda U V (y 6:KP) (y 7:KP)
  have HL:L'= (QuadraticAlgebra.C P:Q A)*L:=by
    ext
    · change P*L.re=_
      simp [re_mul,re_C,im_C]
    · change P*L.im=_
      simp [im_mul,re_C,im_C]
  have HR:∀ z:KP,V*(P*(z/V))=P*z:=by
    intro z
    field_simp
  have HW:W'=scalar d A (QuadraticAlgebra.C P)*pairW d A r s:=by
    have HS:scalar d A (QuadraticAlgebra.C P)=⟨AdjoinRoot.of (cubicP d) P,0⟩:=by ext <;> simp [scalar]
    rw [HS]
    ext
    · change AdjoinRoot.mk (cubicP d) (quad (V*(P*(r.r/V))) (V*(P*(r.a/V))) (V*(P*(r.e/V))))=_
      rw [HR,HR,HR]
      simp only [pairW,re_mul,zero_mul,mul_zero,add_zero]
      exact mk_scale d P r
    · change AdjoinRoot.mk (cubicP d) (quad (P*s.r) (P*s.a) (P*s.e))=_
      simp only [pairW,im_mul,zero_mul,mul_zero,add_zero]
      exact mk_scale d P s
  have hL':IsUnit L':=by
    rw [HL]
    exact ((isUnit_iff_ne_zero.mpr hP).map (algebraMap KP (Q A))).mul hL
  have hD':((y 2:KP)*(y 4:KP)-(y 5:KP)*(y 1:KP))≠0:=by
    have E:((y 2:KP)*(y 4:KP)-(y 5:KP)*(y 1:KP))=P^2/V*delta r s:=by
      change (P*(r.e/V))*(P*s.a)-(P*s.e)*(P*(r.a/V))=_
      unfold delta
      field_simp <;> ring
    rw [E]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ hP) hV) hDelta
  have Ha:pairW d A r s*star (pairW d A r s)=(scalar d A L*star (scalar d A L))*(wstar*star wstar):=by
    rw [hBase]
    exact hW
  have Hscaled:=actual_phase_scale d A P (pairW d A r s) wstar L (QuadraticAlgebra.C C0*Hbase) Ha hN
  change (scalar d A (QuadraticAlgebra.C P)*pairW d A r s)*
      star (scalar d A (QuadraticAlgebra.C P)*pairW d A r s)=
      (scalar d A ((QuadraticAlgebra.C P:Q A)*L)*star (scalar d A ((QuadraticAlgebra.C P:Q A)*L)))*(wstar*star wstar) ∧
    sixNorm d A (scalar d A (QuadraticAlgebra.C P)*pairW d A r s)=
      ((QuadraticAlgebra.C P:Q A)*L*star ((QuadraticAlgebra.C P:Q A)*L))*((QuadraticAlgebra.C P:Q A)*L)*(QuadraticAlgebra.C C0*Hbase) at Hscaled
  rw [←HW,←HL,hBase] at Hscaled
  exact ⟨y 0,y 1,y 2,y 3,y 4,y 5,y 6,y 7,hL',hD',Hscaled⟩

#print axioms field_phase_integral
end D5SmallFieldIntegral
