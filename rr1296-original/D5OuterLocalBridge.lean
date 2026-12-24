import D5FinalOuterPhase
import D5IntegralTransfer
namespace D5OuterLocalBridge
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws
open D5NormCoeffExact D5NormDivisibility D5IntegralTransfer D5QuadraticCubicNorm D5ActualGuard
variable {R K:Type*}[CommRing R][Nontrivial R][Field K]

/-- The integral quadratic algebra maps to the actual field quadratic
    algebra for A=U*V. This uses the actual re/im coordinates. -/
def quadMapUV (i:R→+*K)(U V:R):
    QuadraticAlgebra R (-U*V) 0→+*Q (i U*i V) where
  toFun x:=⟨i x.re,i x.im⟩
  map_zero':=by ext <;> simp
  map_one':=by ext <;> simp
  map_add' a b:=by ext <;> simp [re_add,im_add,map_add]
  map_mul' a b:=by ext <;> simp only [re_mul,im_mul,map_add,map_mul,map_neg,map_zero] <;> ring

theorem quadMapUV_C (i:R→+*K)(U V x:R):
    quadMapUV i U V (QuadraticAlgebra.C x)=QuadraticAlgebra.C (i x):=by
  ext <;> simp [quadMapUV]

theorem quadMapUV_mk (i:R→+*K)(U V x y:R):
    quadMapUV i U V ⟨x,y⟩=⟨i x,i y⟩:=rfl

theorem forward_norm_integral (i:R→+*K)(d U V c Z r a e g b s:R)
    (h:AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
        AdjoinRoot.of (cubicP d) c*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d))):
    AdjoinRoot.of (cubicP (i d)) (i V)*(AdjoinRoot.mk (cubicP (i d)) (quad (i r) (i a) (i e)))^2+
      AdjoinRoot.of (cubicP (i d)) (i U)*(AdjoinRoot.mk (cubicP (i d)) (quad (i g) (i b) (i s)))^2=
        AdjoinRoot.of (cubicP (i d)) (i c)*(AdjoinRoot.of (cubicP (i d)) (i Z)-AdjoinRoot.root (cubicP (i d))) :=by
  obtain ⟨h0,h1,h2⟩:=actual_norm_coeffs _ _ _ _ _ _ _ _ _ _ _ h
  apply norm_coeffs_to_quot
  · simpa only [map_add,map_mul,map_pow,map_ofNat] using congrArg i h0
  · simpa only [map_add,map_mul,map_pow,map_ofNat,map_neg] using congrArg i h1
  · simpa only [map_add,map_mul,map_pow,map_ofNat,map_zero] using congrArg i h2

/-- The actual local six-coordinate output from the §4 witness. -/
noncomputable def localW (d U V r a e g b s:K):Six d (U*V):=
  mkSix d (U*V) ![V*r,V*a,V*e,g,b,s]

noncomputable def beta (d A C0 Z:K):Six d A:=
  ⟨AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)),0⟩

def lambda (U V T H:K):Q (U*V):=⟨T,H⟩

theorem lambda_norm (U V T H m:K)(hm:m=T^2+U*V*H^2):
    lambda U V T H*star (lambda U V T H)=QuadraticAlgebra.C m:=by
  ext
  · simp only [lambda,re_mul,re_star,im_star,re_C,zero_mul,add_zero]
    rw [hm]
    ring
  · simp only [lambda,im_mul,re_star,im_star,zero_mul,add_zero,im_C]
    ring

/-- After multiplying actual integral norm by V, it is exactly the
    six-algebra norm for A=UV,C0=cV, with same beta and same phase. -/
theorem field_norm_to_six (d U V c Z r a e g b s T H m:K)
    (hm:m=T^2+U*V*H^2)
    (hn:AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
      AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2=
        AdjoinRoot.of (cubicP d) (c*m)*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d))):
    let W:=localW d U V r a e g b s
    let L:=lambda U V T H
    W*star W=(scalar d (U*V) L*star (scalar d (U*V) L))*beta d (U*V) (c*V) Z:=by
  let W:=localW d U V r a e g b s
  let L:=lambda U V T H
  change W*star W=(scalar d (U*V) L*star (scalar d (U*V) L))*beta d (U*V) (c*V) Z
  rw [←scalar_star,←map_mul,lambda_norm U V T H m hm]
  have HS:scalar d (U*V) (QuadraticAlgebra.C m)=⟨AdjoinRoot.of (cubicP d) m,0⟩:=by ext <;> simp [scalar]
  rw [HS]
  have HR:W.re=AdjoinRoot.of (cubicP d) V*AdjoinRoot.mk (cubicP d) (quad r a e):=by
    change AdjoinRoot.mk (cubicP d) (quad (V*r) (V*a) (V*e))=_
    exact (D5CayleyActual.mk_scale d V ⟨r,a,e⟩)
  have HI:W.im=AdjoinRoot.mk (cubicP d) (quad g b s):=rfl
  ext
  · simp only [re_mul,re_star,im_star,zero_mul,add_zero,neg_mul,mul_neg,neg_neg,HR,HI,beta]
    change (AdjoinRoot.of (cubicP d) V*AdjoinRoot.mk (cubicP d) (quad r a e))*
      (AdjoinRoot.of (cubicP d) V*AdjoinRoot.mk (cubicP d) (quad r a e))+
        AdjoinRoot.of (cubicP d) (U*V)*AdjoinRoot.mk (cubicP d) (quad g b s)*
        AdjoinRoot.mk (cubicP d) (quad g b s)=_
    simp only [map_mul]
    calc
      _=AdjoinRoot.of (cubicP d) V*(AdjoinRoot.of (cubicP d) V*(AdjoinRoot.mk (cubicP d) (quad r a e))^2+
        AdjoinRoot.of (cubicP d) U*(AdjoinRoot.mk (cubicP d) (quad g b s))^2):=by ring
      _=_:=by rw [hn,map_mul];ring
  · simp only [im_mul,re_star,im_star,zero_mul,add_zero,mul_zero,mul_neg,HR,HI,beta]
    ring

theorem phase_det_to_six (i:R→+*K)(d U V c X Y r a e g b s T H m:R)
    (hN:let B:=QuadraticAlgebra R (-U*V) 0
      N (QuadraticAlgebra.C d:B) ⟨V*r,g⟩ ⟨V*a,b⟩ ⟨V*e,s⟩=
        (QuadraticAlgebra.C (c*V):B)*⟨V*Y,X⟩*(QuadraticAlgebra.C m:B)*⟨T,H⟩)
    (hm:m=T^2+U*V*H^2):
    let W:=localW (i d) (i U) (i V) (i r) (i a) (i e) (i g) (i b) (i s)
    let L:=lambda (i U) (i V) (i T) (i H)
    let H0:Q (i U*i V):=QuadraticAlgebra.C (i c*i V)*⟨i V*i Y,i X⟩
    sixNorm (i d) (i U*i V) W=(L*star L)*L*H0:=by
  let f:=quadMapUV i U V
  have E:=congrArg f hN
  simp only [map_mul] at E
  rw [←N_map] at E
  dsimp only [f] at E
  simp only [quadMapUV_C,quadMapUV_mk,map_mul] at E
  have HM:i m=(i T)^2+i U*i V*(i H)^2:=by simpa only [map_add,map_pow,map_mul] using congrArg i hm
  change sixNorm (i d) (i U*i V) (localW (i d) (i U) (i V) (i r) (i a) (i e) (i g) (i b) (i s))=_
  rw [localW,mkSix,sixNorm_quad,lambda_norm _ _ _ _ _ HM]
  change N (QuadraticAlgebra.C (i d):Q (i U*i V)) ⟨i V*i r,i g⟩ ⟨i V*i a,i b⟩ ⟨i V*i e,i s⟩=
    QuadraticAlgebra.C (i m)*(⟨i T,i H⟩:Q (i U*i V))*(QuadraticAlgebra.C (i c*i V)*⟨i V*i Y,i X⟩)
  rw [E]
  ring

#print axioms forward_norm_integral
#print axioms field_norm_to_six
#print axioms phase_det_to_six
end D5OuterLocalBridge
