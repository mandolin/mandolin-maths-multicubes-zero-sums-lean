import D6GammaFrontWeight
namespace AtlasD6GammaFrontRing
open AtlasD6GammaFrontCubic AtlasD6GammaRawFirst AtlasD6GammaExpression
variable {K L:Type*}[CommRing K][CommRing L]
def W (H:K):K:=2*H^2
def Q0 (H x C:K):K:=27*(W H+x)^2+72*W H*(W H+2*x)*C+72*W H*(W H+x)*C*C-16*(W H)^2*C^4
def aa (H L:K):K:=36*W H*L*L
def DD (H x C:K):K:=12*Q0 H x C
def rh (H L:K):K:=12*W H*aa H L
def rr (H x C L:K):K:=DD H x C*rh H L
def dd (s H x C L:K):K:= -432*((Q0 H x C)^3+(2*aa H L)^3*s^6)
def XX (H x C L:K):K:=2*DD H x C+12*aa H L*(W H+2*x)
def YY (H x C L:K):K:=DD H x C+24*aa H L*x
def ZZ (H x C L:K):K:= -DD H x C-12*aa H L*(W H+x)
def BH (H x C L:K):K:= -6*Q0 H x C-4*W H*aa H L*C*C+3*aa H L*(W H+x)
def FF (H x C L:K):K:=18*aa H L*(W H+2*x)+(DD H x C+24*aa H L*(W H+x))*C-ZZ H x C L*L
abbrev QPair (K:Type*):=K×K
def qa (x y:QPair K):QPair K:=(x.1+y.1,x.2+y.2)
def qs (k:K)(x:QPair K):QPair K:=(k*x.1,k*x.2)
def qm (r:K)(x y:QPair K):QPair K:=(x.1*y.1-r*x.2*y.2,x.1*y.2+x.2*y.1)
def qb (x:QPair K):QPair K:=(x.1,-x.2)
def qn (r:K)(x:QPair K):K:=x.1^2+r*x.2^2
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
def whQ (H x C L:K):Cub (QPair K):=⟨(-2*(BH H x C L)^2-72*Q0 H x C*W H*aa H L*L*L, FF H x C L),(2*BH H x C L,L),(1,0)⟩
def uQ (v0 v1 v2:K):Cub (QPair K):=⟨(1,v0),(0,v1),(0,v2)⟩
def vQ (s H x C L v0 v1 v2:K):Cub (QPair K):=
 let R:=rr H x C L
 let d:=dd s H x C L
 let u:=uQ v0 v1 v2
 cp R d (cp R d (whQ H x C L) u) (cadj R d (cb u))
def gQ (s H x C L v0 v1 v2:K):K:=qn (rr H x C L) (vQ s H x C L v0 v1 v2).c
def wQ (s H x C L v0 v1 v2:K):Cub (QPair K):=
 let v:=vQ s H x C L v0 v1 v2
 cs (rr H x C L) v (qb v.c)
def II (s H x C L v0 v1 v2:K):K:=
 let w:=wQ s H x C L v0 v1 v2
 let g:=gQ s H x C L v0 v1 v2
 dd s H x C L*g*g+2*(w.a.1*w.b.1+rr H x C L*w.a.2*w.b.2)
def hh (H x C L:K):QPair K:=(DD H x C*YY H x C L,XX H x C L)
def BB (H x C L:K):K:=qn (rr H x C L) (hh H x C L)
def tq (s H x C L v0 v1 v2:K):QPair K:=qs (-1) (qm (rr H x C L) (cnq (rr H x C L) (dd s H x C L) (wQ s H x C L v0 v1 v2)) (qb (hh H x C L)))
def HH (s H x C L v0 v1 v2:K):K:=s*DD H x C*gQ s H x C L v0 v1 v2*II s H x C L v0 v1 v2*BB H x C L
def rawFront (s H x C L v0 v1 v2:K):Fin 7→K:=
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
lemma W_field {F:Type*}[Field F][CharZero F](H:F):W H=AtlasD6GammaFrontPhysical.W H:=rfl
lemma Q0_field {F:Type*}[Field F][CharZero F](H x C:F):Q0 H x C=AtlasD6GammaFrontPhysical.Q0 H x C:=rfl
lemma aa_field {F:Type*}[Field F][CharZero F](H L:F):aa H L=AtlasD6GammaFrontPhysical.aa H L:=rfl
lemma DD_field {F:Type*}[Field F][CharZero F](H x C:F):DD H x C=AtlasD6GammaFrontPhysical.DD H x C:=rfl
lemma rh_field {F:Type*}[Field F][CharZero F](H L:F):rh H L=AtlasD6GammaFrontPhysical.rh H L:=rfl
lemma rr_field {F:Type*}[Field F][CharZero F](H x C L:F):rr H x C L=AtlasD6GammaFrontPhysical.rr H x C L:=rfl
lemma dd_field {F:Type*}[Field F][CharZero F](s H x C L:F):dd s H x C L=AtlasD6GammaFrontPhysical.dd s H x C L:=rfl
lemma XX_field {F:Type*}[Field F][CharZero F](H x C L:F):XX H x C L=AtlasD6GammaFrontPhysical.XX H x C L:=rfl
lemma YY_field {F:Type*}[Field F][CharZero F](H x C L:F):YY H x C L=AtlasD6GammaFrontPhysical.YY H x C L:=rfl
lemma ZZ_field {F:Type*}[Field F][CharZero F](H x C L:F):ZZ H x C L=AtlasD6GammaFrontPhysical.ZZ H x C L:=rfl
lemma BH_field {F:Type*}[Field F][CharZero F](H x C L:F):BH H x C L=AtlasD6GammaFrontPhysical.BH H x C L:=rfl
lemma FF_field {F:Type*}[Field F][CharZero F](H x C L:F):FF H x C L=AtlasD6GammaFrontPhysical.FF H x C L:=rfl
lemma qa_field {F:Type*}[Field F][CharZero F](x y:QPair F):qa x y=AtlasD6GammaFrontAlg.qa x y:=rfl
lemma qs_field {F:Type*}[Field F][CharZero F](s:F)(x:QPair F):qs s x=AtlasD6GammaFrontAlg.qs s x:=rfl
lemma qm_field {F:Type*}[Field F][CharZero F](r:F)(x y:QPair F):qm r x y=AtlasD6GammaFrontAlg.qm r x y:=rfl
lemma qb_field {F:Type*}[Field F][CharZero F](x:QPair F):qb x=AtlasD6GammaFrontAlg.qb x:=rfl
lemma qn_field {F:Type*}[Field F][CharZero F](r:F)(x:QPair F):qn r x=AtlasD6GammaFrontAlg.qn r x:=rfl
lemma cb_field {F:Type*}[Field F][CharZero F](x:Cub (QPair F)):cb x=AtlasD6GammaFrontAlg.cb x:=rfl
lemma cp_field {F:Type*}[Field F][CharZero F](r d:F)(x y:Cub (QPair F)):cp r d x y=AtlasD6GammaFrontAlg.cp r d x y:=rfl
lemma cadj_field {F:Type*}[Field F][CharZero F](r d:F)(x:Cub (QPair F)):cadj r d x=AtlasD6GammaFrontAlg.cadj r d x:=rfl
lemma cs_field {F:Type*}[Field F][CharZero F](r:F)(x:Cub (QPair F))(a:QPair F):cs r x a=AtlasD6GammaFrontAlg.cs r x a:=rfl
lemma cnq_field {F:Type*}[Field F][CharZero F](r d:F)(x:Cub (QPair F)):cnq r d x=AtlasD6GammaFrontAlg.cnq r d x:=rfl
lemma whQ_field {F:Type*}[Field F][CharZero F](H x C L:F):whQ H x C L=AtlasD6GammaFrontActual.whQ H x C L:=by simp only [whQ,AtlasD6GammaFrontActual.whQ,BH_field,Q0_field,W_field,aa_field,FF_field]
lemma uQ_field {F:Type*}[Field F][CharZero F](v0 v1 v2:F):uQ v0 v1 v2=AtlasD6GammaFrontActual.uQ v0 v1 v2:=rfl
lemma vQ_field {F:Type*}[Field F][CharZero F](s H x C L v0 v1 v2:F):vQ s H x C L v0 v1 v2=AtlasD6GammaFrontActual.vQ s H x C L v0 v1 v2:=by simp only [vQ,AtlasD6GammaFrontActual.vQ,rr_field,dd_field,uQ_field,whQ_field,cp_field,cadj_field,cb_field]
lemma gQ_field {F:Type*}[Field F][CharZero F](s H x C L v0 v1 v2:F):gQ s H x C L v0 v1 v2=AtlasD6GammaFrontActual.gQ s H x C L v0 v1 v2:=by simp only [gQ,AtlasD6GammaFrontActual.gQ,qn_field,rr_field,vQ_field]
lemma wQ_field {F:Type*}[Field F][CharZero F](s H x C L v0 v1 v2:F):wQ s H x C L v0 v1 v2=AtlasD6GammaFrontActual.wQ s H x C L v0 v1 v2:=by simp only [wQ,AtlasD6GammaFrontActual.wQ,cs_field,rr_field,vQ_field,qb_field]
lemma II_field {F:Type*}[Field F][CharZero F](s H x C L v0 v1 v2:F):II s H x C L v0 v1 v2=AtlasD6GammaFrontActual.II s H x C L v0 v1 v2:=by simp only [II,AtlasD6GammaFrontActual.II,dd_field,gQ_field,wQ_field,rr_field]
lemma hh_field {F:Type*}[Field F][CharZero F](H x C L:F):hh H x C L=AtlasD6GammaFrontActual.hh H x C L:=by simp only [hh,AtlasD6GammaFrontActual.hh,DD_field,YY_field,XX_field]
lemma BB_field {F:Type*}[Field F][CharZero F](H x C L:F):BB H x C L=AtlasD6GammaFrontActual.BB H x C L:=by simp only [BB,AtlasD6GammaFrontActual.BB,qn_field,rr_field,hh_field]
lemma tq_field {F:Type*}[Field F][CharZero F](s H x C L v0 v1 v2:F):tq s H x C L v0 v1 v2=AtlasD6GammaFrontActual.tq s H x C L v0 v1 v2:=by simp only [tq,AtlasD6GammaFrontActual.tq,qs_field,qm_field,rr_field,cnq_field,dd_field,wQ_field,qb_field,hh_field]
lemma HH_field {F:Type*}[Field F][CharZero F](s H x C L v0 v1 v2:F):HH s H x C L v0 v1 v2=AtlasD6GammaFrontActual.HH s H x C L v0 v1 v2:=by simp only [HH,AtlasD6GammaFrontActual.HH,DD_field,gQ_field,II_field,BB_field]
lemma ring_source_field {F:Type*}[Field F][CharZero F](s H x C L v0 v1 v2:F):rawFront s H x C L v0 v1 v2=AtlasD6GammaFrontActual.rawFront s H x C L v0 v1 v2:=by simp only [rawFront,AtlasD6GammaFrontActual.rawFront,DD_field,gQ_field,II_field,BB_field,HH_field,wQ_field,tq_field,rh_field]
def qmap (φ:K→+*L)(x:QPair K):QPair L:=(φ x.1,φ x.2)
def cmap (φ:K→+*L)(x:Cub (QPair K)):Cub (QPair L):=⟨qmap φ x.a,qmap φ x.b,qmap φ x.c⟩
lemma qmap_qa (φ:K→+*L)(x y:QPair K):qmap φ (qa x y)=qa (qmap φ x) (qmap φ y):=by ext <;> simp [qmap,qa]
lemma qmap_qs (φ:K→+*L)(k:K)(x:QPair K):qmap φ (qs k x)=qs (φ k) (qmap φ x):=by ext <;> simp [qmap,qs]
lemma qmap_qm (φ:K→+*L)(r:K)(x y:QPair K):qmap φ (qm r x y)=qm (φ r) (qmap φ x) (qmap φ y):=by ext <;> simp [qmap,qm]
lemma qmap_qb (φ:K→+*L)(x:QPair K):qmap φ (qb x)=qb (qmap φ x):=by ext <;> simp [qmap,qb]
lemma qn_map (φ:K→+*L)(r:K)(x:QPair K):φ (qn r x)=qn (φ r) (qmap φ x):=by simp [qmap,qn]
lemma cmap_cb (φ:K→+*L)(x:Cub (QPair K)):cmap φ (cb x)=cb (cmap φ x):=by ext <;> simp [cmap,cb,qmap,qb]
lemma cmap_cp (φ:K→+*L)(r d:K)(x y:Cub (QPair K)):cmap φ (cp r d x y)=cp (φ r) (φ d) (cmap φ x) (cmap φ y):=by
 unfold cmap cp
 simp only [qmap_qa,qmap_qs,qmap_qm]
lemma cmap_cadj (φ:K→+*L)(r d:K)(x:Cub (QPair K)):cmap φ (cadj r d x)=cadj (φ r) (φ d) (cmap φ x):=by
 unfold cmap cadj
 simp only [qmap_qa,qmap_qs,qmap_qm,map_neg,map_one]
lemma cmap_cs (φ:K→+*L)(r:K)(x:Cub (QPair K))(a:QPair K):cmap φ (cs r x a)=cs (φ r) (cmap φ x) (qmap φ a):=by
 unfold cmap cs
 simp only [qmap_qm]
lemma cnq_map (φ:K→+*L)(r d:K)(x:Cub (QPair K)):qmap φ (cnq r d x)=cnq (φ r) (φ d) (cmap φ x):=by
 have h:=congrArg Cub.a (cmap_cp φ r d x (cadj r d x))
 change qmap φ (cnq r d x)=(cp (φ r) (φ d) (cmap φ x) (cmap φ (cadj r d x))).a at h
 rwa [cmap_cadj] at h
@[simp] lemma W_map (φ:K→+*L)(H:K):φ (W H)=W (φ H):=by simp [W,map_ofNat]
@[simp] lemma Q0_map (φ:K→+*L)(H x C:K):φ (Q0 H x C)=Q0 (φ H) (φ x) (φ C):=by simp [Q0,map_ofNat]
@[simp] lemma aa_map (φ:K→+*L)(H L:K):φ (aa H L)=aa (φ H) (φ L):=by simp [aa,map_ofNat]
@[simp] lemma DD_map (φ:K→+*L)(H x C:K):φ (DD H x C)=DD (φ H) (φ x) (φ C):=by simp [DD,map_ofNat]
@[simp] lemma rh_map (φ:K→+*L)(H L:K):φ (rh H L)=rh (φ H) (φ L):=by simp [rh,map_ofNat]
@[simp] lemma rr_map (φ:K→+*L)(H x C L:K):φ (rr H x C L)=rr (φ H) (φ x) (φ C) (φ L):=by simp [rr,map_ofNat]
@[simp] lemma dd_map (φ:K→+*L)(s H x C L:K):φ (dd s H x C L)=dd (φ s) (φ H) (φ x) (φ C) (φ L):=by simp [dd,map_ofNat]
@[simp] lemma XX_map (φ:K→+*L)(H x C L:K):φ (XX H x C L)=XX (φ H) (φ x) (φ C) (φ L):=by simp [XX,map_ofNat]
@[simp] lemma YY_map (φ:K→+*L)(H x C L:K):φ (YY H x C L)=YY (φ H) (φ x) (φ C) (φ L):=by simp [YY,map_ofNat]
@[simp] lemma ZZ_map (φ:K→+*L)(H x C L:K):φ (ZZ H x C L)=ZZ (φ H) (φ x) (φ C) (φ L):=by simp [ZZ,map_ofNat]
@[simp] lemma BH_map (φ:K→+*L)(H x C L:K):φ (BH H x C L)=BH (φ H) (φ x) (φ C) (φ L):=by simp [BH,map_ofNat]
@[simp] lemma FF_map (φ:K→+*L)(H x C L:K):φ (FF H x C L)=FF (φ H) (φ x) (φ C) (φ L):=by simp [FF,map_ofNat]
@[simp] lemma whQ_map (φ:K→+*L)(H x C L:K):cmap φ (whQ H x C L)=whQ (φ H) (φ x) (φ C) (φ L):=by ext <;> simp [whQ,cmap,qmap,map_ofNat]
@[simp] lemma uQ_map (φ:K→+*L)(v0 v1 v2:K):cmap φ (uQ v0 v1 v2)=uQ (φ v0) (φ v1) (φ v2):=by ext <;> simp [uQ,cmap,qmap]
@[simp] lemma vQ_map (φ:K→+*L)(s H x C L v0 v1 v2:K):
 cmap φ (vQ s H x C L v0 v1 v2)=vQ (φ s) (φ H) (φ x) (φ C) (φ L) (φ v0) (φ v1) (φ v2):=by simp [vQ,cmap_cp,cmap_cadj,cmap_cb]
@[simp] lemma gQ_map (φ:K→+*L)(s H x C L v0 v1 v2:K):
 φ (gQ s H x C L v0 v1 v2)=gQ (φ s) (φ H) (φ x) (φ C) (φ L) (φ v0) (φ v1) (φ v2):=by
 unfold gQ
 rw [qn_map,rr_map]
 have h:=congrArg Cub.c (vQ_map φ s H x C L v0 v1 v2)
 exact congrArg (qn (rr (φ H) (φ x) (φ C) (φ L))) h
@[simp] lemma wQ_map (φ:K→+*L)(s H x C L v0 v1 v2:K):
 cmap φ (wQ s H x C L v0 v1 v2)=wQ (φ s) (φ H) (φ x) (φ C) (φ L) (φ v0) (φ v1) (φ v2):=by
 unfold wQ
 rw [cmap_cs,rr_map,vQ_map,qmap_qb]
 have h:=congrArg Cub.c (vQ_map φ s H x C L v0 v1 v2)
 rw [show qmap φ (vQ s H x C L v0 v1 v2).c=(vQ (φ s) (φ H) (φ x) (φ C) (φ L) (φ v0) (φ v1) (φ v2)).c from h]
@[simp] lemma II_map (φ:K→+*L)(s H x C L v0 v1 v2:K):
 φ (II s H x C L v0 v1 v2)=II (φ s) (φ H) (φ x) (φ C) (φ L) (φ v0) (φ v1) (φ v2):=by
 have ha:=congrArg Cub.a (wQ_map φ s H x C L v0 v1 v2)
 have hb:=congrArg Cub.b (wQ_map φ s H x C L v0 v1 v2)
 have h0:=congrArg Prod.fst ha
 have h1:=congrArg Prod.snd ha
 have h2:=congrArg Prod.fst hb
 have h3:=congrArg Prod.snd hb
 unfold II
 simp only [map_add,map_mul,map_ofNat,dd_map,gQ_map,rr_map]
 rw [show φ (wQ s H x C L v0 v1 v2).a.1=_ from h0,show φ (wQ s H x C L v0 v1 v2).a.2=_ from h1,show φ (wQ s H x C L v0 v1 v2).b.1=_ from h2,show φ (wQ s H x C L v0 v1 v2).b.2=_ from h3]
@[simp] lemma hh_map (φ:K→+*L)(H x C L:K):qmap φ (hh H x C L)=hh (φ H) (φ x) (φ C) (φ L):=by ext <;> simp [hh,qmap]
@[simp] lemma BB_map (φ:K→+*L)(H x C L:K):φ (BB H x C L)=BB (φ H) (φ x) (φ C) (φ L):=by simp [BB,qn_map]
@[simp] lemma tq_map (φ:K→+*L)(s H x C L v0 v1 v2:K):
 qmap φ (tq s H x C L v0 v1 v2)=tq (φ s) (φ H) (φ x) (φ C) (φ L) (φ v0) (φ v1) (φ v2):=by
 simp [tq,qmap_qs,qmap_qm,qmap_qb,cnq_map]
@[simp] lemma HH_map (φ:K→+*L)(s H x C L v0 v1 v2:K):
 φ (HH s H x C L v0 v1 v2)=HH (φ s) (φ H) (φ x) (φ C) (φ L) (φ v0) (φ v1) (φ v2):=by simp [HH]
lemma rawFront_map (φ:K→+*L)(s H x C L v0 v1 v2:K):
 (fun i=>φ (rawFront s H x C L v0 v1 v2 i))=rawFront (φ s) (φ H) (φ x) (φ C) (φ L) (φ v0) (φ v1) (φ v2):=by
 have hb:=congrArg Cub.b (wQ_map φ s H x C L v0 v1 v2)
 have h0:=congrArg Prod.fst hb
 have h1:=congrArg Prod.snd hb
 have ht:=tq_map φ s H x C L v0 v1 v2
 have h2:=congrArg Prod.fst ht
 have h3:=congrArg Prod.snd ht
 funext i;fin_cases i <;> simp [rawFront,map_ofNat] <;> first | exact h0 | exact h1 | exact h2 | exact h3 | rw [show φ (wQ s H x C L v0 v1 v2).b.1=_ from h0] | rw [show φ (wQ s H x C L v0 v1 v2).b.2=_ from h1] | rw [show φ (tq s H x C L v0 v1 v2).1=_ from h2] | rw [show φ (tq s H x C L v0 v1 v2).2=_ from h3]
def out (s H x C L v0 v1 v2:K)(i:Fin 5):K:=AtlasD6GammaExpression.eval (rawFront s H x C L v0 v1 v2) (rawExpr i)
theorem out_map (φ:K→+*L)(s H x C L v0 v1 v2:K)(i:Fin 5):
 φ (out s H x C L v0 v1 v2 i)=out (φ s) (φ H) (φ x) (φ C) (φ L) (φ v0) (φ v1) (φ v2) i:=by
 unfold out
 rw [AtlasD6GammaSplitRing.map_expr,rawFront_map]
#print axioms out_map
end AtlasD6GammaFrontRing