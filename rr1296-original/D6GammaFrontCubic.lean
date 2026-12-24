import D6GammaFrontGeometry
namespace AtlasD6GammaFrontCubic
open AtlasD6GammaSplitBase
variable {K:Type*}[Field K][CharZero K]
@[ext] structure Cub (K:Type*) where
 a:K
 b:K
 c:K
def cm (d:K)(x y:Cub K):Cub K:=⟨x.a*y.a+d*(x.b*y.c+x.c*y.b),x.a*y.b+x.b*y.a+d*x.c*y.c,x.a*y.c+x.b*y.b+x.c*y.a⟩
def adj (d:K)(x:Cub K):Cub K:=⟨x.a*x.a-d*x.b*x.c,d*x.c*x.c-x.a*x.b,x.b*x.b-x.a*x.c⟩
def sc (s:K)(x:Cub K):Cub K:=⟨s*x.a,s*x.b,s*x.c⟩
def cn (d:K)(x:Cub K):K:=cnorm d x.a x.b x.c
lemma cm_comm (d:K)(x y:Cub K):cm d x y=cm d y x:=by ext <;> simp [cm] <;> ring
lemma cm_assoc (d:K)(x y z:Cub K):cm d (cm d x y) z=cm d x (cm d y z):=by ext <;> simp [cm] <;> ring
lemma cm_scale (d s t:K)(x y:Cub K):cm d (sc s x) (sc t y)=sc (s*t) (cm d x y):=by ext <;> simp [cm,sc] <;> ring
lemma cm_adj (d:K)(x:Cub K):cm d x (adj d x)=⟨cn d x,0,0⟩:=by ext <;> simp [cm,adj,cn,cnorm] <;> ring
lemma cm_constant (d s:K)(x:Cub K):cm d x ⟨s,0,0⟩=sc s x:=by ext <;> simp [cm,sc] <;> ring
lemma cm_move (d:K)(a b c e:Cub K):cm d (cm d a b) (cm d c e)=cm d (cm d a c) (cm d b e):=by
 rw [cm_assoc,←cm_assoc d b c e,cm_comm d b c,cm_assoc d c b e,←cm_assoc]
def vp (d:K)(wp up um:Cub K):Cub K:=cm d (cm d wp up) (adj d um)
def vm (d:K)(wm up um:Cub K):Cub K:=cm d (cm d wm um) (adj d up)
lemma vv_product (d:K)(wp wm up um:Cub K):
 cm d (vp d wp up um) (vm d wm up um)=sc (cn d up*cn d um) (cm d wp wm):=by
 unfold vp vm
 rw [cm_move d (cm d wp up) (adj d um) (cm d wm um) (adj d up)]
 rw [cm_move d wp up wm um,cm_comm d (adj d um) (adj d up),cm_assoc]
 rw [←cm_move d up (adj d up) um (adj d um),cm_adj,cm_adj]
 rw [cm_constant]
 ext <;> simp [cm,sc] <;> ring

#print axioms vv_product
end AtlasD6GammaFrontCubic