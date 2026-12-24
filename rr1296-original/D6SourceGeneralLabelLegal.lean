import D6SourceGeneralLabelFibreSpecs
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortLocality AtlasD6FourDLocality
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralTapes D6ActualVmat D6LiteralAdjMV D6ActualProjectedTagOne
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined GammaActualActiveFloor
noncomputable section
variable {K:Type*}[Field K][CharZero K]
variable (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(d:Fin 364→ℚ)
def labelNorm (φ:ℚ→+*K):K[X]:=norm3 GammaActualLowerTerminal.P (pol φ d (labelA s x T L d)) (pol φ d (labelB s x T L d)) (pol φ d (labelC s x T L d))
lemma labelLegal (φ:ℚ→+*K)(hd:∀j,φ (d j)≠0)(h:FourLowerSession φ d s.raw s.q s.pts)(h181:d 181=s.raw 181+s.raw 182*s.q)(j:Fin 4){l m n:Nat}(st:Stage ℚ l m n)
 (root:d (supportRead j)=s.raw (supportRead j)*(actualSupportD d (width j-1) (padded (List.ofFn (labelFibre s x T L d j).D)) (List.ofFn st.H)).1.num+s.raw (supportReadNext j)*s.q):
 legalStep φ d s.q (labelNorm s x T L d φ) st (materializeGeneral d s.raw j (labelA s x T L d) (labelB s x T L d) (labelC s x T L d) st.H (labelFibre s x T L d j)):=by
 obtain ⟨hm,hn,hz,hu⟩:=labelFibre_specs s x T L φ d hd h h181 j
 exact materializeGeneral_legal φ d s.raw hd s.q j st _ _ _ _ hm hn hz hu root
variable (v:Fin 364→ℤ)
local notation "S" => labelStartQ v
local notation "D" => ldActual x T L v
lemma labelLegal0 (φ:ℚ→+*K)(hd:∀j,φ (D j)≠0):
 legalStep φ D (S).q (labelNorm S x T L D φ) (labelStage0 S x T L D) (materializeGeneral D (S).raw 0 (labelA S x T L D) (labelB S x T L D) (labelC S x T L D) (labelStage0 S x T L D).H (labelFibre S x T L D 0)):=by
 apply labelLegal S x T L D φ hd (labelLower x T L v φ) (labelRoot181 x T L v)
 exact labelSupportRoots x T L v 0
lemma labelLegal1 (φ:ℚ→+*K)(hd:∀j,φ (D j)≠0):
 legalStep φ D (S).q (labelNorm S x T L D φ) (labelS1 S x T L D) (materializeGeneral D (S).raw 1 (labelA S x T L D) (labelB S x T L D) (labelC S x T L D) (labelS1 S x T L D).H (labelFibre S x T L D 1)):=by
 apply labelLegal S x T L D φ hd (labelLower x T L v φ) (labelRoot181 x T L v)
 rw [labelS1H]
 exact labelSupportRoots x T L v 1
lemma labelLegal2 (φ:ℚ→+*K)(hd:∀j,φ (D j)≠0):
 legalStep φ D (S).q (labelNorm S x T L D φ) (labelS2 S x T L D) (materializeGeneral D (S).raw 2 (labelA S x T L D) (labelB S x T L D) (labelC S x T L D) (labelS2 S x T L D).H (labelFibre S x T L D 2)):=by
 apply labelLegal S x T L D φ hd (labelLower x T L v φ) (labelRoot181 x T L v)
 rw [labelS2H]
 exact labelSupportRoots x T L v 2
lemma labelLegal3 (φ:ℚ→+*K)(hd:∀j,φ (D j)≠0):
 legalStep φ D (S).q (labelNorm S x T L D φ) (labelS3 S x T L D) (materializeGeneral D (S).raw 3 (labelA S x T L D) (labelB S x T L D) (labelC S x T L D) (labelS3 S x T L D).H (labelFibre S x T L D 3)):=by
 apply labelLegal S x T L D φ hd (labelLower x T L v φ) (labelRoot181 x T L v)
 rw [labelS3H]
 exact labelSupportRoots x T L v 3
#print axioms labelLegal0
#print axioms labelLegal1
#print axioms labelLegal2
#print axioms labelLegal3
end
end AtlasD6SourceLabel