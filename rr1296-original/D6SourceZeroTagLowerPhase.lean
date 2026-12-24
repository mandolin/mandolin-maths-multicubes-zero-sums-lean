import D6SourceGenericLowerPhase
import D6SourceZeroTagActualInputs
import D6SourceZeroTagGuard
import D6SourceGeneralLabelLowerPhase
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6ActualLowerSession AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortLocality AtlasD6FourDLocality AtlasD6SourceExactAudit AtlasD6Tag1Ungarded
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralTapes D6ActualVmat D6LiteralAdjMV D6ActualProjectedTagOne
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined GammaActualActiveFloor AtlasD6WeightedUpper
noncomputable section
variable {K:Type*}[Field K][CharZero K]
variable (v:Fin 364→ℤ)
local notation "S" => labelStartQ v
local notation "D" => zdActual v
attribute [local irreducible] lateZGeneral stageEZGeneral lateDD lateYGeneral lateEGeneral zeroBank zeroFold zeroG4 zeroAA zeroLateY zeroLateD zeroLateE zeroFieldNorm
theorem zeroActualLower_phase (φ:ℚ→+*K)(hd:∀j,φ (D j)≠0)(negate:Bool):
 ((pol φ D (zeroLateY S D negate))^3-GammaActualUpperPE.Pe (intPhase negate:K))%ₘ(pol φ D (zeroLateD S D negate))=C (φ (q v))*pol φ D (zeroLateE S D negate):=by
 let s:=S
 let d:=D
 let G:=zeroFoldG s d
 let a:=zeroA (zeroAA s d)
 let b:=zeroB (zeroAA s d)
 let c:=zeroC (zeroAA s d)
 let st:=zeroFold s d
 have hS:=zeroSimpleRoots s
 have h215:d 215=s.raw 215*(lead215 G).num+s.raw 216*s.q:=by
   unfold G;rw [zeroFoldG_eq]
   exact zbank_root215 s (labelPointX v) (labelPointY v) (labelPointZ v)
 have h228:d 228=s.raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d s.raw s.q G))) (List.ofFn (projectionRGeneral d 6 a b c))).1.num+s.raw 229*s.q:=by
   unfold G;rw [zeroFoldG_eq]
   exact zbank_root228 s (labelPointX v) (labelPointY v) (labelPointZ v)
 have hN:=zeroActualFoldResidual v φ hd
 have hg:pol φ d G=pol φ d st.G:=by
   rfl
 have hn:norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)=pol φ d st.H*pol φ d G+C (φ s.q)*pol φ d st.err:=by
   rw [hg]
   unfold zeroFieldNorm at hN
   exact hN
 unfold zeroLateY zeroLateD zeroLateE
 exact genericLowerSameBank_phase φ d s.raw hd s.q G negate 6 (by decide) (by decide) a b c h215 hS.1 h228 hS.2.1 hS.2.2.1 hS.2.2.2.1 st.H st.err hn
#print axioms zeroActualLower_phase
end
end AtlasD6SourceLabel
