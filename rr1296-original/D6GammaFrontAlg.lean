import D6GammaFrontWh
namespace AtlasD6GammaFrontAlg
open AtlasD6GammaFrontCubic AtlasD6GammaFrontPhysical AtlasD6GammaFrontWh
variable {K:Type*}[Field K][CharZero K]
abbrev QPair (K:Type*):=K×K
def qa (x y:QPair K):QPair K:=(x.1+y.1,x.2+y.2)
def qs (k:K)(x:QPair K):QPair K:=(k*x.1,k*x.2)
def qm (r:K)(x y:QPair K):QPair K:=(x.1*y.1-r*x.2*y.2,x.1*y.2+x.2*y.1)
def qb (x:QPair K):QPair K:=(x.1,-x.2)
def qn (r:K)(x:QPair K):K:=x.1^2+r*x.2^2
def qe (J:K)(x:QPair K):K:=x.1+J*x.2
lemma qe_add (J:K)(x y:QPair K):qe J (qa x y)=qe J x+qe J y:=by unfold qe qa;ring
lemma qe_scale (J t:K)(x:QPair K):qe J (qs t x)=t*qe J x:=by unfold qe qs;ring
lemma qe_mul (r J:K)(x y:QPair K)(h:J^2= -r):qe J (qm r x y)=qe J x*qe J y:=by unfold qe qm;linear_combination -(x.2*y.2)*h
lemma qe_bar (J:K)(x:QPair K):qe J (qb x)=qe (-J) x:=by unfold qe qb;ring
lemma qe_norm (r J:K)(x:QPair K)(h:J^2= -r):qn r x=qe J x*qe (-J) x:=by unfold qe qn;linear_combination x.2^2*h
def pc (x:Cub (QPair K)) (J:K):Cub K:=⟨qe J x.a,qe J x.b,qe J x.c⟩
def cb (x:Cub (QPair K)):Cub (QPair K):=⟨qb x.a,qb x.b,qb x.c⟩
def cp (r d:K)(x y:Cub (QPair K)):Cub (QPair K):=
 ⟨qa (qm r x.a y.a) (qs d (qa (qm r x.b y.c) (qm r x.c y.b))),
   qa (qa (qm r x.a y.b) (qm r x.b y.a)) (qs d (qm r x.c y.c)),
   qa (qa (qm r x.a y.c) (qm r x.b y.b)) (qm r x.c y.a)⟩
def cadj (r d:K)(x:Cub (QPair K)):Cub (QPair K):=
 ⟨qa (qm r x.a x.a) (qs (-d) (qm r x.b x.c)),
   qa (qs d (qm r x.c x.c)) (qs (-1) (qm r x.a x.b)),
   qa (qm r x.b x.b) (qs (-1) (qm r x.a x.c))⟩
def cs (r:K)(x:Cub (QPair K))(a:QPair K):Cub (QPair K):=⟨qm r x.a a,qm r x.b a,qm r x.c a⟩
def cnq (r d:K)(x:Cub (QPair K)):QPair K:=(cp r d x (cadj r d x)).a
lemma pc_cp (r d J:K)(h:J^2= -r)(x y:Cub (QPair K)):
 pc (cp r d x y) J=cm d (pc x J) (pc y J):=by
 ext <;> simp [pc,cp,cm,qe_add,qe_scale,qe_mul _ _ _ _ h] <;> ring
lemma pc_cadj (r d J:K)(h:J^2= -r)(x:Cub (QPair K)):
 pc (cadj r d x) J=adj d (pc x J):=by
 ext <;> simp [pc,cadj,adj,qe_add,qe_scale,qe_mul _ _ _ _ h] <;> ring
lemma pc_cs (r J:K)(h:J^2= -r)(x:Cub (QPair K))(a:QPair K):
 pc (cs r x a) J=sc (qe J a) (pc x J):=by
 ext <;> simp [pc,cs,sc,qe_mul _ _ _ _ h] <;> ring
lemma pc_cb (J:K)(x:Cub (QPair K)):pc (cb x) J=pc x (-J):=by
 ext <;> simp [pc,cb,qe_bar]
lemma pc_cnq (r d J:K)(h:J^2= -r)(x:Cub (QPair K)):
 qe J (cnq r d x)=cn d (pc x J):=by
 have hh:=congrArg Cub.a (pc_cp r d J h x (cadj r d x))
 change qe J (cnq r d x)=(cm d (pc x J) (pc (cadj r d x) J)).a at hh
 rw [pc_cadj _ _ _ h,cm_adj] at hh
 exact hh
#print axioms pc_cp
#print axioms pc_cnq
end AtlasD6GammaFrontAlg