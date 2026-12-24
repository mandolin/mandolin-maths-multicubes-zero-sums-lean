import D6SourceZeroTagFibreSpecs
import D6SourceGeneralLabelFoldResidual
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6ActualLowerSession AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortLocality AtlasD6FourDLocality
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralTapes D6ActualVmat D6LiteralAdjMV D6ActualProjectedTagOne
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined GammaActualActiveFloor
noncomputable section
variable {K:Type*}[Field K][CharZero K]
variable (s:Start ℚ)(d:Fin 364→ℚ)
def zeroFieldNorm (φ:ℚ→+*K):K[X]:=norm3 GammaActualLowerTerminal.P (pol φ d (zeroA (zeroAA s d))) (pol φ d (zeroB (zeroAA s d))) (pol φ d (zeroC (zeroAA s d)))
def zeroSupportRoot (j:Fin 4){l:Nat}(H:Fin l→Port (Fin 364) ℚ):Prop:=
 d (supportRead j)=s.raw (supportRead j)*(actualSupportD d (width j-1) (padded (List.ofFn (zeroFibre s d j).D)) (List.ofFn H)).1.num+s.raw (supportReadNext j)*s.q
lemma zeroLegal (φ:ℚ→+*K)(hd:∀j,φ (d j)≠0)(h:FourLowerSession φ d s.raw s.q s.pts)(h181:d 181=s.raw 181+s.raw 182*s.q)(j:Fin 4){l m n:Nat}(st:Stage ℚ l m n)
 (root:zeroSupportRoot s d j st.H):
 legalStep φ d s.q (zeroFieldNorm s d φ) st (materializeGeneral d s.raw j (zeroA (zeroAA s d)) (zeroB (zeroAA s d)) (zeroC (zeroAA s d)) st.H (zeroFibre s d j)):=by
 obtain ⟨hm,hn,hz,hu⟩:=zeroFibre_specs s φ d hd h h181 j
 exact materializeGeneral_legal φ d s.raw hd s.q j st _ _ _ _ hm hn hz hu root
theorem zeroFoldResidual (φ:ℚ→+*K)(hd:∀j,φ (d j)≠0)(h:FourLowerSession φ d s.raw s.q s.pts)(h181:d 181=s.raw 181+s.raw 182*s.q)
 (h0:zeroSupportRoot s d 0 (zeroStage0 s d).H)
 (h1:zeroSupportRoot s d 1 (zeroS1 s d).H)
 (h2:zeroSupportRoot s d 2 (zeroS2 s d).H)
 (h3:zeroSupportRoot s d 3 (zeroS3 s d).H):
 residual φ d s.q (zeroFieldNorm s d φ) (zeroFold s d):=by
 have a0:residual φ d s.q (zeroFieldNorm s d φ) (zeroStage0 s d):=zeroStartup_residual φ d hd s.q (zeroAA s d)
 have a1:residual φ d s.q (zeroFieldNorm s d φ) (zeroS1 s d):=useFibre_preserves φ d hd s.q _ _ _ a0 (zeroLegal s d φ hd h h181 0 _ h0)
 have a2:residual φ d s.q (zeroFieldNorm s d φ) (zeroS2 s d):=useFibre_preserves φ d hd s.q _ _ _ a1 (zeroLegal s d φ hd h h181 1 _ h1)
 have a3:residual φ d s.q (zeroFieldNorm s d φ) (zeroS3 s d):=useFibre_preserves φ d hd s.q _ _ _ a2 (zeroLegal s d φ hd h h181 2 _ h2)
 exact useFibre_preserves φ d hd s.q _ _ _ a3 (zeroLegal s d φ hd h h181 3 _ h3)
#print axioms zeroLegal
#print axioms zeroFoldResidual
end
end AtlasD6SourceLabel
