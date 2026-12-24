import D6LabelResidual
set_option linter.all false
namespace AtlasD6LabelFoldActual
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6ActualVmat D6LiteralAdjMV D6LiteralTapes
open AtlasD6LabelResidual AtlasD6LabelActualStage AtlasD6LabelRootBank AtlasD6LabelRootSupport AtlasD6LabelRootSame AtlasD6LabelPacked AtlasD6UniversalStart AtlasD6GenericLabelFold AtlasD6GenericLabelPacks AtlasD6GenericLabelBasis AtlasD6GenericActualStart
open GammaActualAllFixedNat GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualActiveFloor AtlasD6ActualIntegerAllInputs AtlasD6ActualLowerSession
variable {K:Type*}[Field K][CharZero K]
local notation "PT" => Port (Fin 364) ℚ
noncomputable section
variable (x:Tag)(B:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(v:Fin 364→ℤ)
local notation "s" => Qstart v
local notation "d" => ld x B v
def Npoly (φ:ℚ→+*K):K[X]:=norm3 GammaActualLowerTerminal.P (pol φ d (lA x B s d)) (pol φ d (lB x B s d)) (pol φ d (lC x B s d))
lemma spec0 (φ:ℚ→+*K)(hd:∀j,φ (d j)≠0):
 LabelSpecs φ d (Qstart v).raw (Qstart v).q 0 (lA x B s d) (lB x B s d) (lC x B s d) (lS0 x B s d).H (lF x B s d 0):=by
 have hr:=allSupportRoots x B v 0
 rw [lS0H]
 exact labelPacked_specs x.n B φ d (Qstart v).raw hd (Qstart v).q (Qstart v).pts (lu s d) (li s d) (actualLower x B v φ) (lr181 x B v) 0 _ hr
lemma spec1 (φ:ℚ→+*K)(hd:∀j,φ (d j)≠0):
 LabelSpecs φ d (Qstart v).raw (Qstart v).q 1 (lA x B s d) (lB x B s d) (lC x B s d) (lS1 x B s d).H (lF x B s d 1):=by
 have hr:=allSupportRoots x B v 1
 rw [lS1H]
 exact labelPacked_specs x.n B φ d (Qstart v).raw hd (Qstart v).q (Qstart v).pts (lu s d) (li s d) (actualLower x B v φ) (lr181 x B v) 1 _ hr
lemma spec2 (φ:ℚ→+*K)(hd:∀j,φ (d j)≠0):
 LabelSpecs φ d (Qstart v).raw (Qstart v).q 2 (lA x B s d) (lB x B s d) (lC x B s d) (lS2 x B s d).H (lF x B s d 2):=by
 have hr:=allSupportRoots x B v 2
 rw [lS2H]
 exact labelPacked_specs x.n B φ d (Qstart v).raw hd (Qstart v).q (Qstart v).pts (lu s d) (li s d) (actualLower x B v φ) (lr181 x B v) 2 _ hr
lemma spec3 (φ:ℚ→+*K)(hd:∀j,φ (d j)≠0):
 LabelSpecs φ d (Qstart v).raw (Qstart v).q 3 (lA x B s d) (lB x B s d) (lC x B s d) (lS3 x B s d).H (lF x B s d 3):=by
 have hr:=allSupportRoots x B v 3
 rw [lS3H]
 exact labelPacked_specs x.n B φ d (Qstart v).raw hd (Qstart v).q (Qstart v).pts (lu s d) (li s d) (actualLower x B v φ) (lr181 x B v) 3 _ hr
theorem residual4 (φ:ℚ→+*K)(hd:∀j,φ (d j)≠0)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (hOld:∀ a b:K,(a=U ∨ a=U*W ∨ a=U*W^2)→(b=I ∨ b= -I)→
 OldRows a b x (labAB x.n) (fixedStart a b (basisData B) (value φ d∘lAA x B s d))):
 D6Tag1PhysicalOrchestration.residual φ d (Qstart v).q (Npoly x B v φ) (lS4 x B s d):=by
 have hr0:=stage_res0 x B v φ hd U I W hu hi hw hw' hOld
 have hr1:=labelStep_preserves φ d (Qstart v).raw hd (Qstart v).q 0 (lS0 x B s d) (lA x B s d) (lB x B s d) (lC x B s d) (lF x B s d 0) hr0 (spec0 x B v φ hd)
 have hr2:=labelStep_preserves φ d (Qstart v).raw hd (Qstart v).q 1 (lS1 x B s d) (lA x B s d) (lB x B s d) (lC x B s d) (lF x B s d 1) hr1 (spec1 x B v φ hd)
 have hr3:=labelStep_preserves φ d (Qstart v).raw hd (Qstart v).q 2 (lS2 x B s d) (lA x B s d) (lB x B s d) (lC x B s d) (lF x B s d 2) hr2 (spec2 x B v φ hd)
 exact labelStep_preserves φ d (Qstart v).raw hd (Qstart v).q 3 (lS3 x B s d) (lA x B s d) (lB x B s d) (lC x B s d) (lF x B s d 3) hr3 (spec3 x B v φ hd)
#print axioms residual4
end
end AtlasD6LabelFoldActual