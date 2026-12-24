import D6SourceGeneralLabelActualLower
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6SourceExactAudit AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6Tag1Ungarded AtlasD6ActualLowerSession AtlasD6PolyEmbed364 AtlasD6ActualFinalPoly AtlasD6FinalNormalMap
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalActualELiteral D6Tag1ActualCRT GammaActualAllFixedNat
noncomputable section
variable {K:Type*}[Field K][CharZero K]
variable (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
theorem labelGuardedDefect (φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)(v:Fin 364→ℤ)(hq:q v≠0)(hd:∀j,ldActual x T L v j≠0)(old:LabelOld x T L v φ U I W):
 defect (labelOut (labelStartQ v) x T L false false 0)=0:=by
 have hdk:∀j,φ (ldActual x T L v j)≠0:=fun j=>(map_ne_zero φ).2 (hd j)
 have hy:=labelActualLower x T L v φ hdk U I W hu hi hw hw' ((map_ne_zero φ).2 hq) old
 have h274:ldActual x T L v 274=ctrEta (labelStartQ v).raw+ctrXi (labelStartQ v).raw*(labelStartQ v).q:=(labelSimpleRoots x T L (labelStartQ v)).2.2.2.2
 exact labelOut_guarded_from_lower φ (labelStartQ v) x T L hdk h274 hy
theorem labelDefect_poly_zero (φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (old:∀v:Fin 364→ℤ,q v≠0→(∀j,ldActual x T L v j≠0)→LabelOld x T L v φ U I W):
 defect (labelOut labelStartP x T L false false 0)=0:=by
 apply labelSpecialize x T L
 intro v hq hd
 rw [defect_map,labelOut_eval]
 exact labelGuardedDefect x T L φ U I W hu hi hw hw' v hq hd (old v hq hd)
theorem labelAllRaw_conditional (φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (old:∀v:Fin 364→ℤ,q v≠0→(∀j,ldActual x T L v j≠0)→LabelOld x T L v φ U I W)(v:Fin 364→ℤ):
 let o:=labelOut (labelStartQ v) x T L false false 0
 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2:=by
 have h:=congrArg (ev v) (labelDefect_poly_zero x T L φ U I W hu hi hw hw' old)
 rw [defect_map,labelOut_eval,map_zero] at h
 exact sub_eq_zero.mp h
#print axioms labelGuardedDefect
#print axioms labelAllRaw_conditional
end
end AtlasD6SourceLabel