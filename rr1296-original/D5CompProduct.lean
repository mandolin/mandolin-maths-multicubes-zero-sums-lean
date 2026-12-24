import D5CRTNormPhase
namespace D5CompProduct
open QuadraticAlgebra
variable {R:Type*}[CommRing R]

theorem comp_product (A α C0 Z r a s b:R)
    (h0:r^2-α^2*a^2+A*(s^2-α^2*b^2)=C0*Z)
    (h1:2*r*a-α*a^2+A*(2*s*b-α*b^2)= -C0):
    let Q:=QuadraticAlgebra R (-A) 0
    let x:Q:=⟨r,s⟩
    let y:Q:=⟨a,b⟩
    x*star x-(QuadraticAlgebra.C α)^2*y*star y=QuadraticAlgebra.C (C0*Z) ∧
    x*star y+y*star x-QuadraticAlgebra.C α*y*star y=QuadraticAlgebra.C (-C0):=by
  dsimp only
  constructor
  · ext <;> simp only [pow_two,re_mul,im_mul,re_add,im_add,re_sub,im_sub,re_star,im_star,re_C,im_C,zero_mul,mul_zero,zero_add,add_zero] <;>
      try ring <;> linear_combination h0
  · ext <;> simp only [pow_two,re_mul,im_mul,re_add,im_add,re_sub,im_sub,re_star,im_star,re_C,im_C,zero_mul,mul_zero,zero_add,add_zero] <;>
      try ring <;> linear_combination h1

#print axioms comp_product
end D5CompProduct
