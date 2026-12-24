import D5CRTAssemble
namespace D5CRTReadOriginal
open QuadraticAlgebra Polynomial D5NormDivisibility D5NormCoeffExact D5IntegralTransfer
variable {R:Type*}[CommRing R][Nontrivial R]

/-- Read actual normalized q coefficients back to original r,a,e and g,b,s.
    The same V is a unit; original coordinate order is retained. -/
theorem read_original (U V c d Z:R)(hV:IsUnit V)
    (w0 w1 w2:QuadraticAlgebra R (-U*V) 0)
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

#print axioms read_original
end D5CRTReadOriginal
