import D6SourceGenericLowerPhase
import D6SourceGeneralLabelActualLower
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6ActualLowerSession AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortLocality AtlasD6FourDLocality AtlasD6SourceExactAudit AtlasD6Tag1Ungarded
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralTapes D6ActualVmat D6LiteralAdjMV D6ActualProjectedTagOne
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined GammaActualActiveFloor AtlasD6WeightedUpper
noncomputable section
variable {K:Type*}[Field K][CharZero K]
variable (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ)
local notation "S" => labelStartQ v
local notation "D" => ldActual x T L v
attribute [local irreducible] lateZGeneral stageEZGeneral lateDD lateYGeneral lateEGeneral labelBank labelFold labelG4 labelG0 labelAA labelA labelB labelC labelLateY labelLateD labelLateE labelNorm
theorem labelActualLower_phase (φ:ℚ→+*K)(hd:∀j,φ (D j)≠0)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)(hq:φ (q v)≠0)(old:LabelOld x T L v φ U I W)(negate:Bool):
 ((pol φ D (labelLateY S x T L D negate))^3-GammaActualUpperPE.Pe (intPhase negate:K))%ₘ(pol φ D (labelLateD S x T L D negate))=C (φ (q v))*pol φ D (labelLateE S x T L D negate):=by
 let s:=S
 let d:=D
 let G:=labelFoldG s x T L d
 let a:=labelA s x T L d
 let b:=labelB s x T L d
 let c:=labelC s x T L d
 let st:=labelFold s x T L d
 have hS:=labelSimpleRoots x T L s
 have h215:d 215=s.raw 215*(lead215 G).num+s.raw 216*s.q:=by
   unfold G;rw [labelFoldG_eq]
   exact lbank_root215 s x T L (labelPointX v) (labelPointY v) (labelPointZ v)
 have h228:d 228=s.raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d s.raw s.q G))) (List.ofFn (projectionRGeneral d (labelRank x) a b c))).1.num+s.raw 229*s.q:=by
   unfold G;rw [labelFoldG_eq]
   exact lbank_root228 s x T L (labelPointX v) (labelPointY v) (labelPointZ v)
 have hN:=labelFoldResidual x T L v φ hd U I W hu hi hw hw' hq old
 have hg:pol φ d G=pol φ d st.G:=by
   unfold G labelFoldG
   exact pol_fin_cast_read φ d (by decide) st.G
 have hn:norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)=pol φ d st.H*pol φ d G+C (φ s.q)*pol φ d st.err:=by
   rw [hg]
   unfold labelNorm at hN
   exact hN
 unfold labelLateY labelLateD labelLateE
 exact genericLowerSameBank_phase φ d s.raw hd s.q G negate (labelRank x) (labelRank_pos x) (labelRank_bound9 x) a b c h215 hS.1 h228 hS.2.1 hS.2.2.1 hS.2.2.2.1 st.H st.err hn
#print axioms labelActualLower_phase
end
end AtlasD6SourceLabel