import D6SourceGenericWeightedUpper
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceUniversal AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6SourceExactAudit AtlasD6Tag1Ungarded AtlasD6ActualLowerSession AtlasD6PolyEmbed364 AtlasD6ActualFinalPoly AtlasD6FinalNormalMap AtlasD6PortMap AtlasD6WeightedUpper
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalActualELiteral D6Tag1ActualCRT GammaActualAllFixedNat
noncomputable section
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
def labelWeightedOut (s:Start A)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(negate sg:Bool)(k:Nat):=
 let d:=labelBank s x T L
 outWeightedDirect d s.raw (sourceUpperDirect negate sg k d s.raw s.q (labelLateD s x T L d negate) (labelLateY s x T L d negate) (labelLateE s x T L d negate)) (k+1)
theorem labelWeightedOut_map (s:Start A)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(f:A→+*B)(hf:ScalarReflect f)(negate sg:Bool)(k:Nat):
 tupleMap f (labelWeightedOut s x T L negate sg k)=labelWeightedOut (mapStart f s) x T L negate sg k:=by
 unfold labelWeightedOut
 rw [outWeightedDirect_map,sourceUpperDirect_map,labelLateD_map s x T L f hf,labelLateY_map s x T L f hf,labelLateE_map s x T L f hf,labelBank_map s x T L f hf]
 rfl
variable (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
theorem labelWeightedOut_eval (v:Fin 364→ℤ)(negate sg:Bool)(k:Nat):
 tupleMap (ev v) (labelWeightedOut labelStartP x T L negate sg k)=labelWeightedOut (labelStartQ v) x T L negate sg k:=by
 rw [labelWeightedOut_map labelStartP x T L (ev v) (evReflect v),evalStart]
attribute [local irreducible] labelBank labelLateY labelLateE bankPoly sourcePhysicalSameChartUpper sourceUpperDirect tag1Clear tag1Normal
theorem labelWeightedOut_guarded_lower {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(s:Start ℚ)(negate sg:Bool)(k:Nat)
 (hd:∀j,φ (labelBank s x T L j)≠0)(h274:labelBank s x T L 274=ctrEta s.raw+ctrXi s.raw*s.q)
 (hY:let d:=labelBank s x T L; ((bankPoly φ d (labelLateY s x T L d negate))^3-GammaActualUpperPE.Pe (intPhase negate:K))%ₘ(bankPoly φ d (labelLateD s x T L d negate))=C (φ s.q)*bankPoly φ d (labelLateE s x T L d negate)):
 defect (labelWeightedOut s x T L negate sg k)=0:=by
 let d:=labelBank s x T L
 let D:=labelLateD s x T L d negate
 have hD: (bankPoly φ d D).Monic ∧ (bankPoly φ d D).natDegree=9:=by
   unfold D labelLateD lateDD bankPoly
   exact monic9Tape_spec φ d _
 rw [labelWeightedOut]
 exact genericWeightedUpper_guarded φ d s.raw s.q negate sg k D (labelLateY s x T L d negate) (labelLateE s x T L d negate) hd h274 hD.1 hD.2 hY
#print axioms labelWeightedOut_eval
#print axioms labelWeightedOut_guarded_lower
end
end AtlasD6SourceLabel