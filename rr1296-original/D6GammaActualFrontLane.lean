import D6GammaFrontExprSource
namespace AtlasD6GammaActualFrontLane
open AtlasD6GammaLanes AtlasD6GammaPure AtlasD6GammaJoint AtlasD6GammaFrontExpr AtlasD6GammaFrontExprSource AtlasD6GammaFrontSpecialize AtlasD6GammaExpression
open AdjoinRoot
variable {K A:Type*}[CommRing K][CommRing A]
def frontJ (ctx:Ctx K)(s H C L v0 v1 v2:K)(i:Fin 7):J K:=
 je ctx ![jc s,jc H,jx,jc C,jc L,jc v0,jc v1,jc v2] (rawFront (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) i)
lemma frontJ_read (φ:K→+*A)(u:A)(ctx:Ctx K)(s H C L v0 v1 v2:K)(hy:u^3=φ ctx.V)(i:Fin 7):
 pureRead φ u (frontJ ctx s H C L v0 v1 v2 i)=AtlasD6GammaFrontRing.rawFront (φ s) (φ H) u (φ C) (φ L) (φ v0) (φ v1) (φ v2) i:=by
 unfold frontJ
 rw [pure_je _ _ _ _ hy]
 have hvec:(fun i=>pureRead φ u (![jc s,jc H,jx,jc C,jc L,jc v0,jc v1,jc v2] i))=![φ s,φ H,u,φ C,φ L,φ v0,φ v1,φ v2]:=by
  funext i;fin_cases i <;> simp [jc,jx,pureRead]
 rw [hvec]
 have hh:=congrFun (rawFront_eval (![φ s,φ H,u,φ C,φ L,φ v0,φ v1,φ v2]) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)) i
 exact hh
noncomputable section
variable {F:Type*}[Field F][CharZero F]
theorem front_pureFirst (ctx:Ctx F)(s H C L v0 v1 v2:F)(hV:ctx.V=2*(s^6-H^6)):
 pureFirst (of (cubic ctx.V)) (root (cubic ctx.V)) (frontJ ctx s H C L v0 v1 v2)=0:=by
 let φ:=of (cubic ctx.V)
 let u:=root (cubic ctx.V)
 have hu:u^3=φ ctx.V:=root_cube _
 have hu':u^3=φ (2*(s^6-H^6)):=by rw [←hV];exact hu
 change pureFirst φ u (frontJ ctx s H C L v0 v1 v2)=0
 unfold pureFirst
 simp only [frontJ_read _ _ _ _ _ _ _ _ _ _ hu]
 funext i
 have h:=front_all_ring φ s H C L v0 v1 v2 u hu' i
 unfold AtlasD6GammaFrontRing.out at h
 have hh:=congrFun (rawExpr_eval (AtlasD6GammaFrontRing.rawFront (φ s) (φ H) u (φ C) (φ L) (φ v0) (φ v1) (φ v2))) i
 exact hh.symm.trans h
theorem front_middle_A (ca cb:Ctx F)(VB:Fin 7→J F)(s H C L v0 v1 v2 lam mu:F)(shifts:Fin 7→F)
 (hV:ca.V=2*(s^6-H^6))(hn:cb.n≠0)(i:Fin 5):
 PureZero (middle ca cb (frontJ ca s H C L v0 v1 v2) VB lam mu shifts i).a:=
 pureA_zero ca cb (frontJ ca s H C L v0 v1 v2) VB lam mu shifts (front_pureFirst ca s H C L v0 v1 v2 hV) hn i
#print axioms front_middle_A
end
end AtlasD6GammaActualFrontLane