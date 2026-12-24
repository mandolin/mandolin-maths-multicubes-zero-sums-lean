import D6GammaFrontAlg
namespace AtlasD6GammaFrontActual
open AtlasD6GammaFrontAlg AtlasD6GammaFrontCubic AtlasD6GammaFrontPhysical AtlasD6GammaFrontWh AtlasD6GammaFrontTransport
variable {K:Type*}[Field K][CharZero K]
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
lemma pc_wh (H x C L J:K):pc (whQ H x C L) J=wh H x C L J:=by
 ext <;> simp [pc,whQ,wh,qe]
lemma pc_v (s H x C L v0 v1 v2 J:K)(hJ:J^2= -rr H x C L):
 pc (vQ s H x C L v0 v1 v2) J=
 vp (dd s H x C L) (wh H x C L J) (pc (uQ v0 v1 v2) J) (pc (uQ v0 v1 v2) (-J)):=by
 unfold vQ vp
 rw [pc_cp _ _ _ hJ,pc_cp _ _ _ hJ,pc_wh,pc_cadj _ _ _ hJ,pc_cb]
lemma pc_w (s H x C L v0 v1 v2 J:K)(hJ:J^2= -rr H x C L):
 pc (wQ s H x C L v0 v1 v2) J=
 sc (pc (vQ s H x C L v0 v1 v2) (-J)).c (pc (vQ s H x C L v0 v1 v2) J):=by
 unfold wQ
 rw [pc_cs _ _ hJ,qe_bar]
 rfl
lemma g_read (s H x C L v0 v1 v2 J:K)(hJ:J^2= -rr H x C L):
 gQ s H x C L v0 v1 v2=
 (pc (vQ s H x C L v0 v1 v2) J).c*(pc (vQ s H x C L v0 v1 v2) (-J)).c:=by
 unfold gQ pc
 exact qe_norm _ _ _ hJ
lemma pc_tq (s H x C L v0 v1 v2 J:K)(hJ:J^2= -rr H x C L):
 qe J (tq s H x C L v0 v1 v2)= -cn (dd s H x C L) (pc (wQ s H x C L v0 v1 v2) J)*qe (-J) (hh H x C L):=by
 unfold tq
 rw [qe_scale,qe_mul _ _ _ _ hJ,pc_cnq _ _ _ hJ,qe_bar]
 ring
#print axioms pc_v
#print axioms pc_tq
end AtlasD6GammaFrontActual