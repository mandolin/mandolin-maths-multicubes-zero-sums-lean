import D6SourceZeroTagOutputMap
import D6SourceZeroTagLowerPhase
import D6SourceGeneralLabelWeighted
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceUniversal AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6SourceExactAudit AtlasD6Tag1Ungarded AtlasD6ActualLowerSession AtlasD6PolyEmbed364 AtlasD6ActualFinalPoly AtlasD6FinalNormalMap AtlasD6PortMap AtlasD6WeightedUpper
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalActualELiteral D6Tag1ActualCRT GammaActualAllFixedNat
noncomputable section
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
def zeroWeightedOut (s:Start A)(negate sg:Bool)(k:Nat):=
 let d:=zeroBank s
 outWeightedDirect d s.raw (sourceUpperDirect negate sg k d s.raw s.q (zeroLateD s d negate) (zeroLateY s d negate) (zeroLateE s d negate)) (k+1)
theorem zeroWeightedOut_map (s:Start A)(f:A→+*B)(negate sg:Bool)(k:Nat):
 tupleMap f (zeroWeightedOut s negate sg k)=zeroWeightedOut (mapStart f s) negate sg k:=by
 unfold zeroWeightedOut
 rw [outWeightedDirect_map,sourceUpperDirect_map,zeroLateD_map s f,zeroLateY_map s f,zeroLateE_map s f,zeroBank_map s f]
 rfl
theorem zeroWeightedOut_eval (v:Fin 364→ℤ)(negate sg:Bool)(k:Nat):
 tupleMap (ev v) (zeroWeightedOut labelStartP negate sg k)=zeroWeightedOut (labelStartQ v) negate sg k:=by
 rw [zeroWeightedOut_map labelStartP (ev v),evalStart]
attribute [local irreducible] zeroBank zeroLateY zeroLateE bankPoly sourcePhysicalSameChartUpper sourceUpperDirect tag1Clear tag1Normal
theorem zeroWeightedOut_guarded_lower {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(s:Start ℚ)(negate sg:Bool)(k:Nat)
 (hd:∀j,φ (zeroBank s j)≠0)(h274:zeroBank s 274=ctrEta s.raw+ctrXi s.raw*s.q)
 (hY:let d:=zeroBank s; ((bankPoly φ d (zeroLateY s d negate))^3-GammaActualUpperPE.Pe (intPhase negate:K))%ₘ(bankPoly φ d (zeroLateD s d negate))=C (φ s.q)*bankPoly φ d (zeroLateE s d negate)):
 defect (zeroWeightedOut s negate sg k)=0:=by
 let d:=zeroBank s
 let D:=zeroLateD s d negate
 have hD: (bankPoly φ d D).Monic ∧ (bankPoly φ d D).natDegree=9:=by
   unfold D zeroLateD lateDD bankPoly
   exact monic9Tape_spec φ d _
 rw [zeroWeightedOut]
 exact genericWeightedUpper_guarded φ d s.raw s.q negate sg k D (zeroLateY s d negate) (zeroLateE s d negate) hd h274 hD.1 hD.2 hY
#print axioms zeroWeightedOut_eval
#print axioms zeroWeightedOut_guarded_lower
end
end AtlasD6SourceLabel
