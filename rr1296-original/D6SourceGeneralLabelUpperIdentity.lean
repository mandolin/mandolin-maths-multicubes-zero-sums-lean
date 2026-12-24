import D6SourceGeneralLabelInteger
import D6SourceGenericUpperIdentity
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6SourceExactAudit AtlasD6Tag1Ungarded AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6ActualFinalPoly AtlasD6WeightedUpper AtlasD6PhaseUpper AtlasD6UniversalStart
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6PhysicalActualELiteral GammaActualAllFixedNat
noncomputable section
attribute [local irreducible] labelBank labelLateY labelLateE bankPoly sourcePhysicalSameChartUpper sourceUpperDirect tag1Clear tag1Normal
theorem labelOut_guarded_from_lower {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
 (hd:∀j,φ (labelBank s x T L j)≠0)
 (h274:labelBank s x T L 274=ctrEta s.raw+ctrXi s.raw*s.q)
 (hY:let d:=labelBank s x T L; ((bankPoly φ d (labelLateY s x T L d false))^3-GammaActualUpperPE.Pe (1:K))%ₘ(bankPoly φ d (labelLateD s x T L d false))=C (φ s.q)*bankPoly φ d (labelLateE s x T L d false)):
 defect (labelOut s x T L false false 0)=0:=by
 let d:=labelBank s x T L
 let D:=labelLateD s x T L d false
 have hD: (bankPoly φ d D).Monic ∧ (bankPoly φ d D).natDegree=9:=by
   unfold D labelLateD
   exact lateDD_physical_spec φ d s.raw s.q (labelFoldG s x T L d)
 rw [labelOut]
 exact genericUpper_guarded_from_lower φ d s.raw s.q D (labelLateY s x T L d false) (labelLateE s x T L d false) hd h274 hD.1 hD.2 hY
#print axioms labelOut_guarded_from_lower
end
end AtlasD6SourceLabel