import D6GammaActualSplitLane
namespace AtlasD6GammaFrontNorm
open AtlasD6GammaRawFirst AtlasD6GammaSplitBase AtlasD6GammaSplitZero AtlasD6GammaWeights
variable {K:Type*}[Field K][CharZero K]
lemma norm_front (sig b v a d0 z h k T U:K)(hs:sig≠0)
 (hP:a*am a b v+d0*(b+v)+z*A1 d0 a b v=0)
 (hD:d0-z^3=3*h*k/4)
 (hA:A1 d0 a b v≠0)(hh:h*k≠0)
 (hp:T+sig*U= -cnorm d0 a b 1*k/(A1 d0 a b v*(h*k)))
 (hm:T-sig*U= -cnorm d0 (am a b v) v 1*h/(A1 d0 a b v*(h*k))):
 T*T+r sig*U*U=m b v a d0 ∧
 (T-sig*U)*(sig*u0 sig b v a d0-u1 sig b v a d0)= -sig*e sig b v a d0*h ∧
 (T+sig*U)*(sig*u0 sig b v a d0+u1 sig b v a d0)= -sig*e sig b v a d0*k:=by
 have hN:=norm_product d0 a b v z hP
 rw [hD] at hN
 have hh0:h≠0:=fun e=>hh (by rw [e,zero_mul])
 have hk0:k≠0:=fun e=>hh (by rw [e,mul_zero])
 constructor
 · have ht:T*T+r sig*U*U=(T+sig*U)*(T-sig*U):=by unfold r;ring
   rw [ht,hp,hm]
   unfold m
   field_simp [hA,hh0,hk0]
   linear_combination 4*hN
 constructor
 · rw [hm,split_u_minus _ _ _ _ _ hs,show -sig*e sig b v a d0*h= -(sig*e sig b v a d0)*h by ring,split_e _ _ _ _ _ hs]
   unfold m
   field_simp [hA,hh0,hk0]
   linear_combination -27648*(v-b)^3*hN
 · rw [hp,split_u_plus _ _ _ _ _ hs,show -sig*e sig b v a d0*k= -(sig*e sig b v a d0)*k by ring,split_e _ _ _ _ _ hs]
   unfold m
   field_simp [hA,hh0,hk0]
   linear_combination -27648*(v-b)^3*hN
#print axioms norm_front
end AtlasD6GammaFrontNorm