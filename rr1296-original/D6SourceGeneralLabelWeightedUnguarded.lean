import D6SourceGeneralLabelWeighted
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6SourceExactAudit AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6Tag1Ungarded AtlasD6ActualLowerSession AtlasD6PolyEmbed364 AtlasD6ActualFinalPoly AtlasD6FinalNormalMap
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalActualELiteral D6Tag1ActualCRT GammaActualAllFixedNat
noncomputable section
variable {K:Type*}[Field K][CharZero K]
variable (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
theorem labelWeightedGuardedDefect (φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)(negate sg:Bool)(k:Nat)(v:Fin 364→ℤ)(hq:q v≠0)(hd:∀j,ldActual x T L v j≠0)(old:LabelOld x T L v φ U I W):
 defect (labelWeightedOut (labelStartQ v) x T L negate sg k)=0:=by
 have hdk:∀j,φ (ldActual x T L v j)≠0:=fun j=>(map_ne_zero φ).2 (hd j)
 have hy:=labelActualLower_phase x T L v φ hdk U I W hu hi hw hw' ((map_ne_zero φ).2 hq) old negate
 have h274:ldActual x T L v 274=ctrEta (labelStartQ v).raw+ctrXi (labelStartQ v).raw*(labelStartQ v).q:=(labelSimpleRoots x T L (labelStartQ v)).2.2.2.2
 exact labelWeightedOut_guarded_lower x T L φ (labelStartQ v) negate sg k hdk h274 hy
theorem labelWeightedDefect_poly_zero (φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)(negate sg:Bool)(k:Nat)
 (old:∀v:Fin 364→ℤ,q v≠0→(∀j,ldActual x T L v j≠0)→LabelOld x T L v φ U I W):
 defect (labelWeightedOut labelStartP x T L negate sg k)=0:=by
 apply labelSpecialize x T L
 intro v hq hd
 rw [defect_map,labelWeightedOut_eval]
 exact labelWeightedGuardedDefect x T L φ U I W hu hi hw hw' negate sg k v hq hd (old v hq hd)
theorem labelWeightedAllRaw_conditional (φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)(negate sg:Bool)(k:Nat)
 (old:∀v:Fin 364→ℤ,q v≠0→(∀j,ldActual x T L v j≠0)→LabelOld x T L v φ U I W)(v:Fin 364→ℤ):
 let o:=labelWeightedOut (labelStartQ v) x T L negate sg k
 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2:=by
 have h:=congrArg (ev v) (labelWeightedDefect_poly_zero x T L φ U I W hu hi hw hw' negate sg k old)
 rw [defect_map,labelWeightedOut_eval,map_zero] at h
 exact sub_eq_zero.mp h
#print axioms labelWeightedGuardedDefect
#print axioms labelWeightedAllRaw_conditional
end
end AtlasD6SourceLabel