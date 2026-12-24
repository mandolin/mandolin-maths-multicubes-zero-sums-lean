import D6GammaSplitActualBridge
namespace AtlasD6GammaSplitNoGuard
open AtlasD6GammaSplitSource AtlasD6GammaSplitBase AtlasD6GammaSplitZero AtlasD6GammaRawFirst AtlasD6GammaWeights
variable {K:Type*}[Field K][CharZero K]
lemma nm_source (d a b z h k dp c v:K)
 (ha:a=h*c-z*z-b*z)(hDP:dp=3*k/4+(z-b)*c)(hd:d=z^3+3*h*k/4)
 (hv:dp*v= -c*(2*z*z+b*z-h*c)-3*k*(z+b)/4)(hD:dp≠0):
 dp*cnorm d (am a b v) v 1=3*(A1 d a b v)^2*k/4:=by
 have hv':v=(-c*(2*z*z+b*z-h*c)-3*k*(z+b)/4)/dp:=by
  apply (eq_div_iff hD).2
  linear_combination hv
 rw [hv',ha,hd]
 unfold cnorm am A1
 field_simp
 rw [hDP]
 ring
#print axioms nm_source
end AtlasD6GammaSplitNoGuard