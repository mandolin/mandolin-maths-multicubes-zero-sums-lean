import D6SourceGeneralLabelUpperIdentity
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6ActualLowerBank AtlasD6ActualLowerSession AtlasD6ActualStartupValues AtlasD6Tag1Ungarded AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6ActualFinalPoly AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualIntOutput
open AtlasD6DenseSpecialization D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaActualAllFixedNat
noncomputable section
variable (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
theorem labelSimpleRoots (s:Start ℚ):
 labelBank s x T L 217=s.raw 217+s.raw 218*s.q ∧
 labelBank s x T L 230=s.raw 230+s.raw 231*s.q ∧
 labelBank s x T L 241=s.raw 241+s.raw 242*s.q ∧
 labelBank s x T L 252=s.raw 252+s.raw 253*s.q ∧
 labelBank s x T L 274=ctrEta s.raw+ctrXi s.raw*s.q:=by
 simp [labelBank,labelDpFull,labelAllSupport,labelRoot215,labelRoot228,late,dbank,b181,b137,lower,early]
theorem labelSpecialize (p:PP)(H:∀v, q v≠0 → (∀ j,labelBank (labelStartQ v) x T L j≠0) → ev v p=0):p=0:=by
 apply guard_grid_zero p (labelGuard x T L) (labelGuard_ne_zero x T L)
 intro v hv
 exact H v (labelRoots_of_guard x T L v hv).1 (labelRoots_of_guard x T L v hv).2
#print axioms labelSimpleRoots
#print axioms labelSpecialize
end
end AtlasD6SourceLabel