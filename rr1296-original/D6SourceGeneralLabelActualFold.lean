import D6SourceGeneralLabelBankSame
import D6SourceGeneralLabelSimpleRoots
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortMap AtlasD6PortLocality AtlasD6FourDLocality
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralTapes D6PhysicalQuotient GammaActualAllFixedNat
noncomputable section
variable {A:Type*}[CommRing A][Nontrivial A][DecidableEq A]
local notation "PT" => Port (Fin 364) A
lemma physicalStepH (d raw:Fin 364→A)(j:Fin 4){n h l m na nb nc:Nat}(st:Stage A h l m)(a:Fin na→PT)(b:Fin nb→PT)(c:Fin nc→PT)(f:RawFibre A n):
 (physicalFibreGeneral d raw j st a b c f).H=removeH d st.H f.D:=rfl
lemma physicalStepG (d raw:Fin 364→A)(j:Fin 4){n h l m na nb nc:Nat}(st:Stage A h l m)(a:Fin na→PT)(b:Fin nb→PT)(c:Fin nc→PT)(f:RawFibre A n):
 (physicalFibreGeneral d raw j st a b c f).G=quotTape d (n:=n+1) (padded (List.ofFn f.D)) st.G:=rfl
variable (s:Start A)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
lemma labelS1H (d:Fin 364→A):(labelS1 s x T L d).H=labelH1 s x T L d:=by unfold labelS1;rw [physicalStepH];rfl
lemma labelS2H (d:Fin 364→A):(labelS2 s x T L d).H=labelH2 s x T L d:=by unfold labelS2;rw [physicalStepH,labelS1H];rfl
lemma labelS3H (d:Fin 364→A):(labelS3 s x T L d).H=labelH3 s x T L d:=by unfold labelS3;rw [physicalStepH,labelS2H];rfl
lemma labelS1G (d:Fin 364→A)(k:Fin 25):(labelS1 s x T L d).G (Fin.cast (by decide) k)=labelG1 s x T L d k:=by unfold labelS1;rw [physicalStepG];rfl
lemma labelS2G (d:Fin 364→A)(k:Fin 22):(labelS2 s x T L d).G (Fin.cast (by decide) k)=labelG2 s x T L d k:=by
 unfold labelS2;rw [physicalStepG]
 have h:(labelS1 s x T L d).G=labelG1 s x T L d:=funext (labelS1G s x T L d)
 rw [h];rfl
lemma labelS3G (d:Fin 364→A)(k:Fin 16):(labelS3 s x T L d).G (Fin.cast (by decide) k)=labelG3 s x T L d k:=by
 unfold labelS3;rw [physicalStepG]
 have h:(labelS2 s x T L d).G=labelG2 s x T L d:=funext (labelS2G s x T L d)
 rw [h];rfl
theorem labelFoldG_eq (d:Fin 364→A):labelFoldG s x T L d=labelG4 s x T L d:=by
 funext k
 unfold labelFoldG labelFold;rw [physicalStepG]
 have h:(labelS3 s x T L d).G=labelG3 s x T L d:=funext (labelS3G s x T L d)
 rw [h];rfl
#print axioms labelS3H
#print axioms labelFoldG_eq
end
end AtlasD6SourceLabel