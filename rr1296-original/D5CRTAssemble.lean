import D5CRTNormPhase
namespace D5CRTAssemble
open QuadraticAlgebra D5NormDivisibility D5CubicCRTNorm D5CRTNormPhase
variable {R:Type*}[CommRing R]

/-- The physical original cubic component construction over Q=R[j].
    Every coefficient is in Q; only the scalar units 3α² and C0 divide.
    The true eta has norm one without dividing the original H. -/
theorem assemble (A α C0 Z:R)(H t0 x y:QuadraticAlgebra R (-A) 0)
    (hα:IsUnit (3*α^2))(hC:IsUnit C0)
    (hH:QuadraticAlgebra.norm H=C0*(Z^3-α^3))
    (ht:QuadraticAlgebra.norm t0*(Z^2+α*Z+α^2)=1)
    (h0:x*star x-(QuadraticAlgebra.C α)^2*y*star y=QuadraticAlgebra.C (C0*Z))
    (h1:x*star y+y*star x-QuadraticAlgebra.C α*y*star y=QuadraticAlgebra.C (-C0))
    (hN2:QuadraticAlgebra.norm (N2 (QuadraticAlgebra.C α) x y)=C0^2*(Z^2+α*Z+α^2)):
    let Q:=QuadraticAlgebra R (-A) 0
    let α':Q:=QuadraticAlgebra.C α
    let D:Q:=QuadraticAlgebra.C (α^3)
    ∃ w0 w1 w2 eta:Q,
      w0+α'*w1+α'^2*w2=H*t0 ∧ w0-α'^2*w2=x ∧ w1-α'*w2=y ∧
      w0*star w0+D*(w1*star w2+w2*star w1)=QuadraticAlgebra.C (C0*Z) ∧
      w0*star w1+w1*star w0+D*w2*star w2=QuadraticAlgebra.C (-C0) ∧
      w0*star w2+w1*star w1+w2*star w0=0 ∧
      QuadraticAlgebra.norm eta=1 ∧ N D w0 w1 w2=(QuadraticAlgebra.C C0)*H*eta:=by
  let Q:=QuadraticAlgebra R (-A) 0
  let i:R→+*Q:=algebraMap R Q
  let α':Q:=i α
  let D:Q:=i (α^3)
  have hD:α'^3=D:=by exact (map_pow i α 3).symm
  have hα':IsUnit (3*α'^2):=by simpa only [α',map_mul,map_pow,map_ofNat] using hα.map i
  let k:Q:=((hα'.unit⁻¹:Qˣ):Q)
  have hk:k*(3*α'^2)=1:=by
    calc
      _=k*(hα'.unit:Q):=congrArg (fun z:Q=>k*z) hα'.unit_spec.symm
      _=1:=Units.inv_mul _
  let w2:=k*(H*t0-x-α'*y)
  let w1:=y+α'*w2
  let w0:=x+α'^2*w2
  obtain ⟨he,hx,hy⟩:=lift_coords α' k (H*t0) x y hk
  change w0+α'*w1+α'^2*w2=H*t0 at he
  change w0-α'^2*w2=x at hx
  change w1-α'*w2=y at hy
  have starC (a:R):star (i a)=i a:=by
    change star (QuadraticAlgebra.C a:Q)=QuadraticAlgebra.C a
    ext <;> simp only [re_star,im_star,re_C,im_C,neg_zero,zero_mul,mul_zero,add_zero,zero_add]
  have se:star w0+α'*star w1+α'^2*star w2=star (H*t0):=by
    have Hs:=congrArg star he
    simp only [star_add,star_mul,star_pow,α',starC] at Hs
    calc
      _=star w0+star w1*i α+star w2*(i α)^2:=by unfold α';ring
      _=star t0*star H:=Hs
      _=star (H*t0):=(star_mul H t0).symm
  have sx:star w0-α'^2*star w2=star x:=by
    have Hs:=congrArg star hx
    simp only [star_sub,star_mul,star_pow,α',starC] at Hs
    unfold α';linear_combination Hs
  have sy:star w1-α'*star w2=star y:=by
    have Hs:=congrArg star hy
    simp only [star_sub,star_mul,α',starC] at Hs
    unfold α';linear_combination Hs
  let B:=w0*star w0+D*(w1*star w2+w2*star w1)
  let C:=w0*star w1+w1*star w0+D*w2*star w2
  let E:=w0*star w2+w1*star w1+w2*star w0
  obtain ⟨M₀,M₁,M₂⟩:=mul_eval α' w0 w1 w2 (star w0) (star w1) (star w2)
  simp only [hD,he,hx,hy,se,sx,sy] at M₀ M₁ M₂
  have Hnorm:QuadraticAlgebra.norm (H*t0)=C0*(Z-α):=by
    rw [map_mul,hH]
    calc
      _=C0*(Z-α)*(QuadraticAlgebra.norm t0*(Z^2+α*Z+α^2)):=by ring
      _=_:=by rw [ht,mul_one]
  have Mprod:(H*t0)*star (H*t0)=i (C0*(Z-α)):=by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,Hnorm]
  have B0:B+α'*C+α'^2*E=i (C0*Z)+α'*i (-C0)+α'^2*0:=by
    change _=_;rw [M₀,Mprod];simp only [map_mul,map_sub,map_neg];unfold α';ring
  have C0':B-α'^2*E=i (C0*Z)-α'^2*0:=by
    simpa [B,C,E] using M₁.trans h0
  have E0:C-α'*E=i (-C0)-α'*0:=by
    simpa [B,C,E] using M₂.trans h1
  obtain ⟨B',C',E'⟩:=coords_injective α' B C E (i (C0*Z)) (i (-C0)) 0 hα' B0 C0' E0
  let kC:R:=((hC.unit⁻¹:Rˣ):R)
  have hkC:kC*C0=1:=by
    calc
      _=kC*(hC.unit:R):=congrArg (fun z:R=>kC*z) hC.unit_spec.symm
      _=1:=Units.inv_mul _
  let eta:=i kC*t0*N2 α' x y
  have hiC:i kC*i C0=1:=by rw [←map_mul,hkC,map_one]
  refine ⟨w0,w1,w2,eta,he,hx,hy,B',C',E',?_,?_⟩
  · have HH:QuadraticAlgebra.norm (i kC)=kC^2:=by
      change QuadraticAlgebra.norm (QuadraticAlgebra.C kC:Q)=kC^2
      rw [QuadraticAlgebra.norm_def]
      simp only [re_C,im_C,mul_zero,zero_mul,add_zero,sub_zero,pow_two]
    have HN:QuadraticAlgebra.norm (N2 α' x y)=C0^2*(Z^2+α*Z+α^2):=hN2
    simp only [eta,map_mul,HH,HN]
    calc
      _=(kC*C0)^2*(QuadraticAlgebra.norm t0*(Z^2+α*Z+α^2)):=by ring
      _=1:=by rw [hkC,ht];simp
  · change N D w0 w1 w2=i C0*H*eta
    rw [←hD,norm_factor,he,hx,hy]
    change H*t0*N2 α' x y=i C0*H*eta
    unfold eta
    calc
      _=(i kC*i C0)*(H*t0*N2 α' x y):=by rw [hiC,one_mul]
      _=_:=by ring

#print axioms assemble
end D5CRTAssemble
