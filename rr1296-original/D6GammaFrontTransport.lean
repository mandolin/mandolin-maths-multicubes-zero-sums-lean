import D6GammaFrontCubic
namespace AtlasD6GammaFrontTransport
open AtlasD6GammaFrontCubic AtlasD6GammaSplitBase
variable {K:Type*}[Field K][CharZero K]
def trans (D:K)(x:Cub K):Cub K:=⟨x.a/D^2,x.b/D,x.c⟩
lemma trans_cm (D d0:K)(x y:Cub K)(hD:D≠0):
 trans D (cm (D^3*d0) x y)=sc (D^2) (cm d0 (trans D x) (trans D y)):=by
 ext <;> simp [trans,cm,sc] <;> field_simp <;> ring
lemma trans_adj (D d0:K)(x:Cub K)(hD:D≠0):
 trans D (adj (D^3*d0) x)=sc (D^2) (adj d0 (trans D x)):=by
 ext <;> simp [trans,adj,sc] <;> field_simp <;> ring
lemma trans_sc (D s:K)(x:Cub K):trans D (sc s x)=sc s (trans D x):=by
 ext <;> simp [trans,sc] <;> ring
lemma trans_vp (D d0:K)(wp up um:Cub K)(hD:D≠0):
 trans D (vp (D^3*d0) wp up um)=sc (D^6) (vp d0 (trans D wp) (trans D up) (trans D um)):=by
 unfold vp
 rw [trans_cm _ _ _ _ hD,trans_cm _ _ _ _ hD,trans_adj _ _ _ hD,cm_scale]
 ext <;> simp [sc] <;> ring
lemma trans_vm (D d0:K)(wm up um:Cub K)(hD:D≠0):
 trans D (vm (D^3*d0) wm up um)=sc (D^6) (vm d0 (trans D wm) (trans D up) (trans D um)):=by
 unfold vm
 rw [trans_cm _ _ _ _ hD,trans_cm _ _ _ _ hD,trans_adj _ _ _ hD,cm_scale]
 ext <;> simp [sc] <;> ring
def normalize (x:Cub K):Cub K:=sc (1/x.c) x
lemma normalize_c (x:Cub K)(hx:x.c≠0):(normalize x).c=1:=by simp [normalize,sc,hx]
lemma normalize_scale (d:K)(x y:Cub K):
 cm d (normalize x) (normalize y)=sc ((1/x.c)*(1/y.c)) (cm d x y):=by unfold normalize;rw [cm_scale]
theorem transport_product (D d0:K)(wp wm up um:Cub K)(hD:D≠0):
 let P:=trans D (vp (D^3*d0) wp up um)
 let M:=trans D (vm (D^3*d0) wm up um)
 cm d0 (normalize P) (normalize M)=
 sc (((1/P.c)*(1/M.c))*(D^6*D^6)*(cn d0 (trans D up)*cn d0 (trans D um))) (cm d0 (trans D wp) (trans D wm)):=by
 dsimp only
 rw [normalize_scale,trans_vp _ _ _ _ _ hD,trans_vm _ _ _ _ _ hD,cm_scale,vv_product]
 ext <;> simp [sc] <;> ring
#print axioms transport_product
end AtlasD6GammaFrontTransport