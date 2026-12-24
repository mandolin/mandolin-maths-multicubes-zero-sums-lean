import D5CubicFieldEmbedding
namespace D5NegativeZNorm
open Polynomial QuadraticAlgebra D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge D5NearOneCubic D5CubicFieldEmbedding

variable {R:Type*}[CommRing R]
/-- Exact algebraic cancellation of the two unit squares, with no
    division by a possibly nonunit cubic element. -/
theorem negative_ratio (Z t d θ a b:R)(hzt:Z*t=1)(ha:a^2=1-t*θ)(hb:b^2=1-d*t^3)(hbu:IsUnit b):
    ∃ s:R,s^2*(Z^3-d)=Z-θ:=by
  let q:R:=((hbu.unit⁻¹:Rˣ):R)
  have hq:q*b=1:=by
    calc
      _=q*(hbu.unit:R):=congrArg (fun z:R=>q*z) hbu.unit_spec.symm
      _=1:=Units.inv_mul _
  have H:t^2*(Z^3-d)=Z*b^2:=by
    rw [hb]
    have H1:(Z*t)^2=1:=by rw [hzt,one_pow]
    linear_combination Z*H1+d*t^2*hzt
  refine ⟨a*q*t,?_⟩
  calc
    _=a^2*q^2*(t^2*(Z^3-d)):=by ring
    _=a^2*Z*(q*b)^2:=by rw [H];ring
    _=a^2*Z:=by rw [hq,one_pow,mul_one]
    _=Z-θ:=by rw [ha];linear_combination -θ*hzt

variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

/-- Original fivetest negative-Z branch: lift both near-one squares
    in the original integral cubic algebra then transfer to Qp.
    Input is t=Z^-1 integral with residue zero; no separability premise. -/
theorem negative_Z_seed (d t:ZP)(A C0 Z h k:KP)(hzt:Z*(t:KP)=1)(ht:PadicInt.toZMod t=0)
    (h2:(2:ZMod p)≠0)(hH:h^2+A*k^2=C0*(Z^3-(d:KP))):
    ∃ w:Six (d:KP) A,w*star w=beta (d:KP) A C0 Z:=by
  obtain ⟨a,b,ha,hb,ha',hb'⟩:=two_near_one_squares d t ht h2
  let F:=cubicFieldMap d
  let e:=AdjoinRoot.of (cubicP (d:KP))
  let θ:=AdjoinRoot.root (cubicP (d:KP))
  have H1:(F a)^2=1-e (t:KP)*θ:=by
    have E:=congrArg F ha'
    rw [map_pow,map_sub,map_one,map_mul,cubicFieldMap_of,cubicFieldMap_root] at E
    exact E
  have H2:(F b)^2=1-e (d:KP)*(e (t:KP))^3:=by
    have E:=congrArg F hb'
    rw [map_pow,cubicFieldMap_of] at E
    change _=e (((1-d*t^3:ZP):KP)) at E
    simp only [PadicInt.coe_sub,PadicInt.coe_one,PadicInt.coe_mul,PadicInt.coe_pow,map_sub,map_one,map_mul,map_pow] at E
    exact E
  have hzt':e Z*e (t:KP)=1:=by rw [←map_mul,hzt,map_one]
  obtain ⟨s,hs⟩:=negative_ratio (e Z) (e (t:KP)) (e (d:KP)) θ (F a) (F b) hzt' H1 H2 (hb.map F)
  let w:Six (d:KP) A:=⟨s*e h,s*e k⟩
  refine ⟨w,?_⟩
  ext
  · simp only [w,beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg]
    calc
      _= s^2*( (e h)^2+e A*(e k)^2):=by ring
      _= s^2*e (C0*(Z^3-(d:KP))):=by rw [←map_pow,←map_pow,←map_mul,←map_add,hH]
      _= e C0*(e Z-θ):=by
        rw [map_mul,map_sub,map_pow]
        linear_combination e C0*hs
  · simp [w,beta,im_mul,re_star,im_star] <;> ring

#print axioms negative_ratio
#print axioms negative_Z_seed
end D5NegativeZNorm

