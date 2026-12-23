import D6GammaSplitJSource
namespace AtlasD6GammaActualSplitLane
open AtlasD6GammaLanes AtlasD6GammaExpression AtlasD6GammaSplitJSource AtlasD6GammaSplitSpecialize AtlasD6GammaJoint AtlasD6GammaPure
open AdjoinRoot
noncomputable section
variable {K:Type*}[Field K][CharZero K]
theorem split_pureFirst (ctx:Ctx K)(s H j b c:K)(hV:ctx.V=2*(s^6-H^6)):
 pureFirst (of (cubic ctx.V)) (root (cubic ctx.V)) (splitJ ctx s H j b c)=0:=by
 let φ:=of (cubic ctx.V)
 let u:=root (cubic ctx.V)
 have hu:u^3=φ ctx.V:=root_cube _
 have hu':u^3=φ (2*(s^6-H^6)):=by rw [←hV];exact hu
 change pureFirst φ u (splitJ ctx s H j b c)=0
 unfold pureFirst
 simp only [splitJ_read _ _ _ _ _ _ _ _ hu]
 funext i
 have h:=split_all_ring φ s H j b c u hu' i
 unfold AtlasD6GammaSplitRing.out at h
 have hh:=congrFun (rawExpr_eval (AtlasD6GammaSplitRing.rawSource (φ s) (φ H) u (φ j) (φ b) (φ c))) i
 exact hh.symm.trans h
theorem split_middle_B (ca cb:Ctx K)(VA:Fin 7→J K)(s H j b c lam mu:K)(shifts:Fin 7→K)
 (hV:cb.V=2*(s^6-H^6))(hn:ca.n≠0)(i:Fin 5):
 PureZero (middle ca cb VA (splitJ cb s H j b c) lam mu shifts i).b:=
 pureB_zero ca cb VA (splitJ cb s H j b c) lam mu shifts (split_pureFirst cb s H j b c hV) hn i
#print axioms split_middle_B
end
end AtlasD6GammaActualSplitLane