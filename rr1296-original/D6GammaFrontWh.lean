import D6GammaFrontPhysical
namespace AtlasD6GammaFrontWh
open AtlasD6GammaFrontGeometry AtlasD6GammaFrontPhysical AtlasD6GammaFrontCubic AtlasD6GammaFrontTransport AtlasD6GammaSplitBase
variable {K:Type*}[Field K][CharZero K]
def wh (H x C L J:K):Cub K:=⟨-2*(BH H x C L)^2-72*Q0 H x C*W H*aa H L*L*L+J*FF H x C L,2*BH H x C L+J*L,1⟩
def whn (r z C L j:K):Cub K:=
 ⟨-k0 r z C L/2+j*ff r z C L,B0 r z C+j*L,1⟩
lemma wh_norm (H x C L J:K)(hH:H≠0)(hD:DD H x C≠0):
 trans (DD H x C) (wh H x C L J)=whn (r0 H x C L) (z0 H x) C L (J/DD H x C):=by
 have hB:=BH_norm H x C L hH hD
 have hF:=FF_norm H x C L hH hD
 have hQ:Q0 H x C≠0:=by intro he;apply hD;unfold DD;rw [he,mul_zero]
 have hterm:72*Q0 H x C*W H*aa H L*L*L/(DD H x C)^2=(r0 H x C L*L^2)/2:=by
  unfold r0 rh DD
  field_simp
  ring
 ext
 · simp only [AtlasD6GammaFrontTransport.trans,wh,whn,k0]
   calc
    _= -(2*BH H x C L/DD H x C)^2/2 -72*Q0 H x C*W H*aa H L*L*L/(DD H x C)^2+(J/DD H x C)*(FF H x C L/DD H x C):=by field_simp <;> ring
    _=_:=by rw [hB,hF,hterm];ring
 · simp only [AtlasD6GammaFrontTransport.trans,wh,whn]
   rw [add_div,hB]
   ring
 · rfl
lemma rr_norm (H x C L J:K)(hD:DD H x C≠0)(hJ:J^2= -rr H x C L):
 (J/DD H x C)^2= -r0 H x C L:=by
 rw [div_pow,hJ]
 unfold rr r0
 field_simp <;> ring
lemma whn_product (r z C L j:K)(hj:j^2= -r)(hL:L^2=r*Q z C/4):
 let P:=whn r z C L j
 let M:=whn r z C L (-j)
 let d:=d0 r z
 (cm d P M).c=0 ∧ (cm d P M).a+Z r z*(cm d P M).b=0:=by
 dsimp [whn,cm]
 have hk:(B0 r z C+j*L)*(B0 r z C+ -j*L)=k0 r z C L:=by unfold k0;linear_combination -L^2*hj
 constructor
 · rw [hk]
   ring
 · have h:=wh_pair r z C L j hj hL
   dsimp only at h
   have ha:am (-k0 r z C L/2+j*ff r z C L) (B0 r z C+j*L) (B0 r z C-j*L)= -k0 r z C L/2+ -j*ff r z C L:=by
    unfold am
    rw [show B0 r z C-j*L=B0 r z C+ -j*L by ring,hk];ring
   rw [ha] at h
   unfold A1 at h
   linear_combination h+(B0 r z C+j*L)*Z r z*hk
#print axioms wh_norm
#print axioms whn_product
end AtlasD6GammaFrontWh