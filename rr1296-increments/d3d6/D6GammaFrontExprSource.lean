import D6GammaFrontExpr
namespace AtlasD6GammaFrontExprSource
open AtlasD6GammaFrontExpr AtlasD6GammaFrontCubic
def W (H:E):E:=2*H^2
def Q0 (H x C:E):E:=27*(W H+x)^2+72*W H*(W H+2*x)*C+72*W H*(W H+x)*C*C-16*(W H)^2*C^4
def aa (H L:E):E:=36*W H*L*L
def DD (H x C:E):E:=12*Q0 H x C
def rh (H L:E):E:=12*W H*aa H L
def rr (H x C L:E):E:=DD H x C*rh H L
def dd (s H x C L:E):E:= -432*((Q0 H x C)^3+(2*aa H L)^3*s^6)
def XX (H x C L:E):E:=2*DD H x C+12*aa H L*(W H+2*x)
def YY (H x C L:E):E:=DD H x C+24*aa H L*x
def ZZ (H x C L:E):E:= -DD H x C-12*aa H L*(W H+x)
def BH (H x C L:E):E:= -6*Q0 H x C-4*W H*aa H L*C*C+3*aa H L*(W H+x)
def FF (H x C L:E):E:=18*aa H L*(W H+2*x)+(DD H x C+24*aa H L*(W H+x))*C-ZZ H x C L*L
abbrev QPair (T:Type*):=T×T
def qa (x y:QPair E):QPair E:=(x.1+y.1,x.2+y.2)
def qs (k:E)(x:QPair E):QPair E:=(k*x.1,k*x.2)
def qm (r:E)(x y:QPair E):QPair E:=(x.1*y.1-r*x.2*y.2,x.1*y.2+x.2*y.1)
def qb (x:QPair E):QPair E:=(x.1,-x.2)
def qn (r:E)(x:QPair E):E:=x.1^2+r*x.2^2
def cb (x:Cub (QPair E)):Cub (QPair E):=⟨qb x.a,qb x.b,qb x.c⟩
def cp (r d:E)(x y:Cub (QPair E)):Cub (QPair E):=
 ⟨qa (qm r x.a y.a) (qs d (qa (qm r x.b y.c) (qm r x.c y.b))),
   qa (qa (qm r x.a y.b) (qm r x.b y.a)) (qs d (qm r x.c y.c)),
   qa (qa (qm r x.a y.c) (qm r x.b y.b)) (qm r x.c y.a)⟩
def cadj (r d:E)(x:Cub (QPair E)):Cub (QPair E):=
 ⟨qa (qm r x.a x.a) (qs (-d) (qm r x.b x.c)),
   qa (qs d (qm r x.c x.c)) (qs (-1) (qm r x.a x.b)),
   qa (qm r x.b x.b) (qs (-1) (qm r x.a x.c))⟩
def cs (r:E)(x:Cub (QPair E))(a:QPair E):Cub (QPair E):=⟨qm r x.a a,qm r x.b a,qm r x.c a⟩
def cnq (r d:E)(x:Cub (QPair E)):QPair E:=(cp r d x (cadj r d x)).a
def whQ (H x C L:E):Cub (QPair E):=⟨(-2*(BH H x C L)^2-72*Q0 H x C*W H*aa H L*L*L, FF H x C L),(2*BH H x C L,L),(1,0)⟩
def uQ (v0 v1 v2:E):Cub (QPair E):=⟨(1,v0),(0,v1),(0,v2)⟩
def vQ (s H x C L v0 v1 v2:E):Cub (QPair E):=
 let R:=rr H x C L
 let d:=dd s H x C L
 let u:=uQ v0 v1 v2
 cp R d (cp R d (whQ H x C L) u) (cadj R d (cb u))
def gQ (s H x C L v0 v1 v2:E):E:=qn (rr H x C L) (vQ s H x C L v0 v1 v2).c
def wQ (s H x C L v0 v1 v2:E):Cub (QPair E):=
 let v:=vQ s H x C L v0 v1 v2
 cs (rr H x C L) v (qb v.c)
def II (s H x C L v0 v1 v2:E):E:=
 let w:=wQ s H x C L v0 v1 v2
 let g:=gQ s H x C L v0 v1 v2
 dd s H x C L*g*g+2*(w.a.1*w.b.1+rr H x C L*w.a.2*w.b.2)
def hh (H x C L:E):QPair E:=(DD H x C*YY H x C L,XX H x C L)
def BB (H x C L:E):E:=qn (rr H x C L) (hh H x C L)
def tq (s H x C L v0 v1 v2:E):QPair E:=qs (-1) (qm (rr H x C L) (cnq (rr H x C L) (dd s H x C L) (wQ s H x C L v0 v1 v2)) (qb (hh H x C L)))
def HH (s H x C L v0 v1 v2:E):E:=s*DD H x C*gQ s H x C L v0 v1 v2*II s H x C L v0 v1 v2*BB H x C L
def rawFront (s H x C L v0 v1 v2:E):Fin 7→E:=
 let D:=DD H x C
 let g:=gQ s H x C L v0 v1 v2
 let I:=II s H x C L v0 v1 v2
 let B:=BB H x C L
 let W0:=HH s H x C L v0 v1 v2
 let w:=wQ s H x C L v0 v1 v2
 let t:=tq s H x C L v0 v1 v2
 ![H*W0,W0*s^3*g*I*B*rh H L,
 H^2*W0*s*I*B*w.b.1,H^2*D*I*B*w.b.2,
 H^3*W0*W0*s*t.1,H^3*W0*D*t.2,W0*s]
variable {K:Type*}[CommRing K]
@[simp] lemma ev_0 (u:Fin 8→K):ev u (0:E)=(0:K):=by change ((0:Nat):K)=0; simp
@[simp] lemma ev_1 (u:Fin 8→K):ev u (1:E)=(1:K):=by change ((1:Nat):K)=1; simp
@[simp] lemma ev_2 (u:Fin 8→K):ev u (2:E)=(2:K):=by rfl
@[simp] lemma ev_3 (u:Fin 8→K):ev u (3:E)=(3:K):=by rfl
@[simp] lemma ev_4 (u:Fin 8→K):ev u (4:E)=(4:K):=by rfl
@[simp] lemma ev_6 (u:Fin 8→K):ev u (6:E)=(6:K):=by rfl
@[simp] lemma ev_8 (u:Fin 8→K):ev u (8:E)=(8:K):=by rfl
@[simp] lemma ev_12 (u:Fin 8→K):ev u (12:E)=(12:K):=by rfl
@[simp] lemma ev_16 (u:Fin 8→K):ev u (16:E)=(16:K):=by rfl
@[simp] lemma ev_18 (u:Fin 8→K):ev u (18:E)=(18:K):=by rfl
@[simp] lemma ev_24 (u:Fin 8→K):ev u (24:E)=(24:K):=by rfl
@[simp] lemma ev_27 (u:Fin 8→K):ev u (27:E)=(27:K):=by rfl
@[simp] lemma ev_36 (u:Fin 8→K):ev u (36:E)=(36:K):=by rfl
@[simp] lemma ev_72 (u:Fin 8→K):ev u (72:E)=(72:K):=by rfl
@[simp] lemma ev_432 (u:Fin 8→K):ev u (432:E)=(432:K):=by rfl
def qev (u:Fin 8→K)(x:QPair E):QPair K:=(ev u x.1,ev u x.2)
def cev (u:Fin 8→K)(x:Cub (QPair E)):Cub (QPair K):=⟨qev u x.a,qev u x.b,qev u x.c⟩
@[simp] lemma qev_qa (u:Fin 8→K)(x y:QPair E):qev u (qa x y)=AtlasD6GammaFrontRing.qa (qev u x) (qev u y):=by ext <;> simp [qev,qa,AtlasD6GammaFrontRing.qa]
@[simp] lemma qev_qs (u:Fin 8→K)(k:E)(x:QPair E):qev u (qs k x)=AtlasD6GammaFrontRing.qs (ev u k) (qev u x):=by ext <;> simp [qev,qs,AtlasD6GammaFrontRing.qs]
@[simp] lemma qev_qm (u:Fin 8→K)(r:E)(x y:QPair E):qev u (qm r x y)=AtlasD6GammaFrontRing.qm (ev u r) (qev u x) (qev u y):=by ext <;> simp [qev,qm,AtlasD6GammaFrontRing.qm]
@[simp] lemma qev_qb (u:Fin 8→K)(x:QPair E):qev u (qb x)=AtlasD6GammaFrontRing.qb (qev u x):=by ext <;> simp [qev,qb,AtlasD6GammaFrontRing.qb]
@[simp] lemma qn_eval (u:Fin 8→K)(r:E)(x:QPair E):ev u (qn r x)=AtlasD6GammaFrontRing.qn (ev u r) (qev u x):=by simp [qev,qn,AtlasD6GammaFrontRing.qn]
@[simp] lemma cev_cb (u:Fin 8→K)(x:Cub (QPair E)):cev u (cb x)=AtlasD6GammaFrontRing.cb (cev u x):=by unfold cev cb AtlasD6GammaFrontRing.cb; simp
@[simp] lemma cev_cp (u:Fin 8→K)(r d:E)(x y:Cub (QPair E)):cev u (cp r d x y)=AtlasD6GammaFrontRing.cp (ev u r) (ev u d) (cev u x) (cev u y):=by unfold cev cp AtlasD6GammaFrontRing.cp; simp
@[simp] lemma cev_cadj (u:Fin 8→K)(r d:E)(x:Cub (QPair E)):cev u (cadj r d x)=AtlasD6GammaFrontRing.cadj (ev u r) (ev u d) (cev u x):=by unfold cev cadj AtlasD6GammaFrontRing.cadj; simp
@[simp] lemma cev_cs (u:Fin 8→K)(r:E)(x:Cub (QPair E))(a:QPair E):cev u (cs r x a)=AtlasD6GammaFrontRing.cs (ev u r) (cev u x) (qev u a):=by unfold cev cs AtlasD6GammaFrontRing.cs; simp
@[simp] lemma cnq_eval (u:Fin 8→K)(r d:E)(x:Cub (QPair E)):qev u (cnq r d x)=AtlasD6GammaFrontRing.cnq (ev u r) (ev u d) (cev u x):=by
 have h:=congrArg Cub.a (cev_cp u r d x (cadj r d x))
 change qev u (cnq r d x)=(AtlasD6GammaFrontRing.cp (ev u r) (ev u d) (cev u x) (cev u (cadj r d x))).a at h
 rwa [cev_cadj] at h
@[simp] lemma W_eval (u:Fin 8→K)(H:E):ev u (W H)=AtlasD6GammaFrontRing.W (ev u H):=by simp [W,AtlasD6GammaFrontRing.W]
@[simp] lemma Q0_eval (u:Fin 8→K)(H x C:E):ev u (Q0 H x C)=AtlasD6GammaFrontRing.Q0 (ev u H) (ev u x) (ev u C):=by simp [Q0,AtlasD6GammaFrontRing.Q0]
@[simp] lemma aa_eval (u:Fin 8→K)(H L:E):ev u (aa H L)=AtlasD6GammaFrontRing.aa (ev u H) (ev u L):=by simp [aa,AtlasD6GammaFrontRing.aa]
@[simp] lemma DD_eval (u:Fin 8→K)(H x C:E):ev u (DD H x C)=AtlasD6GammaFrontRing.DD (ev u H) (ev u x) (ev u C):=by simp [DD,AtlasD6GammaFrontRing.DD]
@[simp] lemma rh_eval (u:Fin 8→K)(H L:E):ev u (rh H L)=AtlasD6GammaFrontRing.rh (ev u H) (ev u L):=by simp [rh,AtlasD6GammaFrontRing.rh]
@[simp] lemma rr_eval (u:Fin 8→K)(H x C L:E):ev u (rr H x C L)=AtlasD6GammaFrontRing.rr (ev u H) (ev u x) (ev u C) (ev u L):=by simp [rr,AtlasD6GammaFrontRing.rr]
@[simp] lemma dd_eval (u:Fin 8→K)(s H x C L:E):ev u (dd s H x C L)=AtlasD6GammaFrontRing.dd (ev u s) (ev u H) (ev u x) (ev u C) (ev u L):=by simp [dd,AtlasD6GammaFrontRing.dd]
@[simp] lemma XX_eval (u:Fin 8→K)(H x C L:E):ev u (XX H x C L)=AtlasD6GammaFrontRing.XX (ev u H) (ev u x) (ev u C) (ev u L):=by simp [XX,AtlasD6GammaFrontRing.XX]
@[simp] lemma YY_eval (u:Fin 8→K)(H x C L:E):ev u (YY H x C L)=AtlasD6GammaFrontRing.YY (ev u H) (ev u x) (ev u C) (ev u L):=by simp [YY,AtlasD6GammaFrontRing.YY]
@[simp] lemma ZZ_eval (u:Fin 8→K)(H x C L:E):ev u (ZZ H x C L)=AtlasD6GammaFrontRing.ZZ (ev u H) (ev u x) (ev u C) (ev u L):=by simp [ZZ,AtlasD6GammaFrontRing.ZZ]
@[simp] lemma BH_eval (u:Fin 8→K)(H x C L:E):ev u (BH H x C L)=AtlasD6GammaFrontRing.BH (ev u H) (ev u x) (ev u C) (ev u L):=by simp [BH,AtlasD6GammaFrontRing.BH]
@[simp] lemma FF_eval (u:Fin 8→K)(H x C L:E):ev u (FF H x C L)=AtlasD6GammaFrontRing.FF (ev u H) (ev u x) (ev u C) (ev u L):=by simp [FF,AtlasD6GammaFrontRing.FF]
@[simp] lemma whQ_eval (u:Fin 8→K)(H x C L:E):cev u (whQ H x C L)=AtlasD6GammaFrontRing.whQ (ev u H) (ev u x) (ev u C) (ev u L):=by ext <;> simp [whQ,cev,qev,AtlasD6GammaFrontRing.whQ]
@[simp] lemma uQ_eval (u:Fin 8→K)(v0 v1 v2:E):cev u (uQ v0 v1 v2)=AtlasD6GammaFrontRing.uQ (ev u v0) (ev u v1) (ev u v2):=by ext <;> simp [uQ,cev,qev,AtlasD6GammaFrontRing.uQ]
@[simp] lemma vQ_eval (u:Fin 8→K)(s H x C L v0 v1 v2:E):
 cev u (vQ s H x C L v0 v1 v2)=AtlasD6GammaFrontRing.vQ (ev u s) (ev u H) (ev u x) (ev u C) (ev u L) (ev u v0) (ev u v1) (ev u v2):=by simp [vQ,AtlasD6GammaFrontRing.vQ]
@[simp] lemma gQ_eval (u:Fin 8→K)(s H x C L v0 v1 v2:E):
 ev u (gQ s H x C L v0 v1 v2)=AtlasD6GammaFrontRing.gQ (ev u s) (ev u H) (ev u x) (ev u C) (ev u L) (ev u v0) (ev u v1) (ev u v2):=by
 unfold gQ AtlasD6GammaFrontRing.gQ
 rw [qn_eval,rr_eval]
 have h:=congrArg Cub.c (vQ_eval u s H x C L v0 v1 v2)
 exact congrArg (AtlasD6GammaFrontRing.qn (AtlasD6GammaFrontRing.rr (ev u H) (ev u x) (ev u C) (ev u L))) h
@[simp] lemma wQ_eval (u:Fin 8→K)(s H x C L v0 v1 v2:E):
 cev u (wQ s H x C L v0 v1 v2)=AtlasD6GammaFrontRing.wQ (ev u s) (ev u H) (ev u x) (ev u C) (ev u L) (ev u v0) (ev u v1) (ev u v2):=by
 unfold wQ AtlasD6GammaFrontRing.wQ
 rw [cev_cs,rr_eval,vQ_eval,qev_qb]
 have h:=congrArg Cub.c (vQ_eval u s H x C L v0 v1 v2)
 rw [show qev u (vQ s H x C L v0 v1 v2).c=(AtlasD6GammaFrontRing.vQ (ev u s) (ev u H) (ev u x) (ev u C) (ev u L) (ev u v0) (ev u v1) (ev u v2)).c from h]
@[simp] lemma II_eval (u:Fin 8→K)(s H x C L v0 v1 v2:E):
 ev u (II s H x C L v0 v1 v2)=AtlasD6GammaFrontRing.II (ev u s) (ev u H) (ev u x) (ev u C) (ev u L) (ev u v0) (ev u v1) (ev u v2):=by
 have ha:=congrArg Cub.a (wQ_eval u s H x C L v0 v1 v2)
 have hb:=congrArg Cub.b (wQ_eval u s H x C L v0 v1 v2)
 have h0:=congrArg Prod.fst ha
 have h1:=congrArg Prod.snd ha
 have h2:=congrArg Prod.fst hb
 have h3:=congrArg Prod.snd hb
 unfold II AtlasD6GammaFrontRing.II
 simp only [ev_add,ev_mul,ev_2,dd_eval,gQ_eval,rr_eval]
 rw [show ev u (wQ s H x C L v0 v1 v2).a.1=_ from h0,show ev u (wQ s H x C L v0 v1 v2).a.2=_ from h1,show ev u (wQ s H x C L v0 v1 v2).b.1=_ from h2,show ev u (wQ s H x C L v0 v1 v2).b.2=_ from h3]
@[simp] lemma hh_eval (u:Fin 8→K)(H x C L:E):qev u (hh H x C L)=AtlasD6GammaFrontRing.hh (ev u H) (ev u x) (ev u C) (ev u L):=by ext <;> simp [hh,qev,AtlasD6GammaFrontRing.hh]
@[simp] lemma BB_eval (u:Fin 8→K)(H x C L:E):ev u (BB H x C L)=AtlasD6GammaFrontRing.BB (ev u H) (ev u x) (ev u C) (ev u L):=by simp [BB,AtlasD6GammaFrontRing.BB]
@[simp] lemma tq_eval (u:Fin 8→K)(s H x C L v0 v1 v2:E):
 qev u (tq s H x C L v0 v1 v2)=AtlasD6GammaFrontRing.tq (ev u s) (ev u H) (ev u x) (ev u C) (ev u L) (ev u v0) (ev u v1) (ev u v2):=by simp [tq,AtlasD6GammaFrontRing.tq]
@[simp] lemma HH_eval (u:Fin 8→K)(s H x C L v0 v1 v2:E):
 ev u (HH s H x C L v0 v1 v2)=AtlasD6GammaFrontRing.HH (ev u s) (ev u H) (ev u x) (ev u C) (ev u L) (ev u v0) (ev u v1) (ev u v2):=by simp [HH,AtlasD6GammaFrontRing.HH]
lemma rawFront_eval (u:Fin 8→K)(s H x C L v0 v1 v2:E):
 (fun i=>ev u (rawFront s H x C L v0 v1 v2 i))=AtlasD6GammaFrontRing.rawFront (ev u s) (ev u H) (ev u x) (ev u C) (ev u L) (ev u v0) (ev u v1) (ev u v2):=by
 have hb:=congrArg Cub.b (wQ_eval u s H x C L v0 v1 v2)
 have h0:=congrArg Prod.fst hb
 have h1:=congrArg Prod.snd hb
 have ht:=tq_eval u s H x C L v0 v1 v2
 have h2:=congrArg Prod.fst ht
 have h3:=congrArg Prod.snd ht
 funext i;fin_cases i <;> simp [rawFront,AtlasD6GammaFrontRing.rawFront] <;> first | rw [show ev u (wQ s H x C L v0 v1 v2).b.1=_ from h0] | rw [show ev u (wQ s H x C L v0 v1 v2).b.2=_ from h1] | rw [show ev u (tq s H x C L v0 v1 v2).1=_ from h2] | rw [show ev u (tq s H x C L v0 v1 v2).2=_ from h3]
#print axioms rawFront_eval
end AtlasD6GammaFrontExprSource