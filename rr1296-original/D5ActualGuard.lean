import D5ActualPadicAvoid
import D5SixNormLaws
namespace D5ActualGuard
open QuadraticAlgebra Polynomial D5SixNormBridge D5NormCoeffExact D5NormDivisibility D5ActualCommonScale D5ActualPadicAvoid
variable {R:Type*}[CommRing R]

/-- Actual norm of the quadratic norm of six-coefficient delta. -/
def guard (d A r a e g b s:R):R:=
  N d (r^2+2*d*a*e+A*(g^2+2*d*b*s))
      (2*r*a+d*e^2+A*(2*g*b+d*s^2))
      (a^2+2*r*e+A*(b^2+2*g*s))

theorem guard_map {S:Type*}[CommRing S](f:R→+*S)(d A r a e g b s:R):
    guard (f d) (f A) (f r) (f a) (f e) (f g) (f b) (f s)=
      f (guard d A r a e g b s):=by
  simp only [guard,N,map_add,map_mul,map_sub,map_pow,map_ofNat]

theorem guard_one (d A:R):guard d A 1 0 0 0 0 0=1:=by simp [guard,N]

variable {K:Type*}[Field K]

noncomputable def mkSix (d A:K)(x:Fin 6→K):Six d A:=
  ⟨AdjoinRoot.mk (cubicP d) (quad (x 0) (x 1) (x 2)),
    AdjoinRoot.mk (cubicP d) (quad (x 3) (x 4) (x 5))⟩

theorem mkSix_unit (d A:K)(x:Fin 6→K)
    (h:guard d A (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)≠0):
    IsUnit (mkSix d A x):=by
  let r:=x 0; let a:=x 1; let e:=x 2
  let g:=x 3; let b:=x 4; let s:=x 5
  let u:=mkSix d A x
  let p:=r^2+2*d*a*e+A*(g^2+2*d*b*s)
  let q:=2*r*a+d*e^2+A*(2*g*b+d*s^2)
  let t:=a^2+2*r*e+A*(b^2+2*g*s)
  have hu:u*star u=QuadraticAlgebra.C (AdjoinRoot.mk (cubicP d) (quad p q t)):=by
    change ((⟨AdjoinRoot.mk (cubicP d) (quad r a e),AdjoinRoot.mk (cubicP d) (quad g b s)⟩:Six d A) * star (⟨AdjoinRoot.mk (cubicP d) (quad r a e),AdjoinRoot.mk (cubicP d) (quad g b s)⟩:Six d A))=_
    ext
    · simp only [re_mul,im_star,re_star,zero_mul,add_zero,re_C,mul_neg,mul_neg,neg_mul,neg_neg]
      rw [←pow_two,mul_assoc,←pow_two,mk_quad_square,mk_quad_square]
      change AdjoinRoot.mk _ _ + AdjoinRoot.mk _ (Polynomial.C A) * AdjoinRoot.mk _ _=_
      rw [←map_mul,←map_add]
      congr 1
      simp only [p,q,t,quad,map_add,map_mul]
      ring
    · simp only [im_mul,im_star,re_star,zero_mul,add_zero,im_C,mul_neg]
      ring
  have huv:IsUnit (AdjoinRoot.mk (cubicP d) (quad p q t)):=
    D5CubicAdjActual.quad_unit d p q t (isUnit_iff_ne_zero.mpr h)
  have H:IsUnit (u*star u):=by rw [hu];simpa only [QuadraticAlgebra.C_eq_algebraMap] using huv.map (algebraMap (B d) (Six d A))
  exact isUnit_of_mul_isUnit_left H

noncomputable def guardPoly (d A:ℚ):MvPolynomial (Fin 6) ℚ:=
  guard (MvPolynomial.C d) (MvPolynomial.C A)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
    (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)

theorem guardPoly_eval (d A:ℚ)(x:Fin 6→ℚ):
    MvPolynomial.eval x (guardPoly d A)=guard d A (x 0) (x 1) (x 2) (x 3) (x 4) (x 5):=by
  unfold guardPoly
  rw [←guard_map (MvPolynomial.eval x)]
  simp

theorem guardPoly_nonzero (d A:ℚ):guardPoly d A≠0:=by
  intro h
  have H:=guardPoly_eval d A (fun i:Fin 6=>if i=0 then 1 else 0)
  rw [h] at H
  simp only [map_zero,if_true,show (1:Fin 6)≠0 from by decide,show (2:Fin 6)≠0 from by decide,show (3:Fin 6)≠0 from by decide,show (4:Fin 6)≠0 from by decide,show (5:Fin 6)≠0 from by decide,if_false,guard_one] at H
  exact zero_ne_one H

theorem actual_delta_CRT_unit (ps:List PrimePlace)(hn:ps.Nodup)(e:PrimePlace→ℕ)
    (loc:∀ p,Fin 6→ℤ_[p.val])(d A:ℚ):
    ∃ x:Fin 6→ℤ,IsUnit (mkSix d A (fun i=>(x i:ℚ))) ∧
      ∀ p,p∈ps→∀ i:Fin 6,
        PadicInt.toZModPow (e p) ((x i:ℤ):ℤ_[p.val])=
        PadicInt.toZModPow (e p) (loc p i):=by
  obtain ⟨x,hx,hxCRT⟩:=actual_six_CRT_avoid ps hn e loc (guardPoly d A) (guardPoly_nonzero d A)
  rw [guardPoly_eval] at hx
  exact ⟨x,mkSix_unit d A _ hx,hxCRT⟩

#print axioms mkSix_unit
#print axioms guardPoly_nonzero
#print axioms actual_delta_CRT_unit
end D5ActualGuard
