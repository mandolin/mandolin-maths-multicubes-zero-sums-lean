import D5ActualPhaseInverse
namespace D5PadicIntegralize
open QuadraticAlgebra Polynomial D5SixNormBridge D5SixNormLaws D5NormCoeffExact D5GeneralCubicRepr
variable {p:ℕ}[Fact p.Prime]

/-- One same ordinary p-power simultaneously integralizes any finite
    tuple of p-adic field coordinates. -/
theorem integralize_fin {k:ℕ}(x:Fin k→ℚ_[p]):
    ∃ n:ℕ,∀ i,‖(p:ℚ_[p])^n*x i‖≤1:=by
  classical
  let n:ℕ:=Finset.univ.sup (fun i:Fin k=>Int.toNat (-(x i).valuation))
  refine ⟨n,fun i=>?_⟩
  have hn:Int.toNat (-(x i).valuation)≤n:=Finset.le_sup (f:=fun i:Fin k=>Int.toNat (-(x i).valuation)) (Finset.mem_univ i)
  by_cases hx:x i=0
  · simp [hx]
  apply (Padic.norm_le_one_iff_val_nonneg _).2
  rw [Padic.valuation_mul (pow_ne_zero _ (NeZero.ne _)) hx,Padic.valuation_pow,Padic.valuation_p]
  omega

/-- Actual six coordinates: multiplication by one ordinary p^n
    preserves the original six algebra and makes every coefficient
    a true p-adic integer, not a separate scaling of the six slots. -/
theorem integralize_six (d A:ℚ_[p])(u:Six d A):
    ∃ n:ℕ,∃ r a e g b s:ℤ_[p],
      scalar d A (QuadraticAlgebra.C ((p:ℚ_[p])^n))*u=
      ⟨AdjoinRoot.mk (cubicP d) (quad (r:ℚ_[p]) (a:ℚ_[p]) (e:ℚ_[p])),
        AdjoinRoot.mk (cubicP d) (quad (g:ℚ_[p]) (b:ℚ_[p]) (s:ℚ_[p]))⟩:=by
  obtain ⟨r,a,e,hr⟩:=cubic_repr d u.re
  obtain ⟨g,b,s,hs⟩:=cubic_repr d u.im
  let coords:Fin 6→ℚ_[p]:= ![r,a,e,g,b,s]
  obtain ⟨n,hn⟩:=integralize_fin coords
  let P:ℚ_[p]:=(p:ℚ_[p])^n
  let y:Fin 6→ℤ_[p]:=fun i=>⟨P*coords i,hn i⟩
  refine ⟨n,y 0,y 1,y 2,y 3,y 4,y 5,?_⟩
  have Hr:u.re=AdjoinRoot.mk (cubicP d) (quad r a e):=hr
  have Hs:u.im=AdjoinRoot.mk (cubicP d) (quad g b s):=hs
  have Hu:u=⟨AdjoinRoot.mk (cubicP d) (quad r a e),AdjoinRoot.mk (cubicP d) (quad g b s)⟩:=by ext <;> assumption
  rw [Hu]
  change (⟨AdjoinRoot.of (cubicP d) P,AdjoinRoot.of (cubicP d) 0⟩:Six d A)*_ =_
  ext <;> simp only [re_mul,im_mul,map_zero,zero_mul,mul_zero,add_zero,zero_add]
  · change AdjoinRoot.of (cubicP d) P*AdjoinRoot.mk (cubicP d) (quad r a e)=
      AdjoinRoot.mk (cubicP d) (quad (P*r) (P*a) (P*e))
    exact (D5CayleyActual.mk_scale d P ⟨r,a,e⟩).symm
  · change AdjoinRoot.of (cubicP d) P*AdjoinRoot.mk (cubicP d) (quad g b s)=
      AdjoinRoot.mk (cubicP d) (quad (P*g) (P*b) (P*s))
    exact (D5CayleyActual.mk_scale d P ⟨g,b,s⟩).symm

#print axioms integralize_fin
#print axioms integralize_six
end D5PadicIntegralize
