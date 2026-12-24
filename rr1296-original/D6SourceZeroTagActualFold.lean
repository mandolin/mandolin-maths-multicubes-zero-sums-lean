import D6SourceZeroTagBank
import D6SourceGeneralLabelActualFold
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortMap AtlasD6PortLocality AtlasD6FourDLocality
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralTapes D6PhysicalQuotient GammaActualAllFixedNat
noncomputable section
variable {A:Type*}[CommRing A][Nontrivial A][DecidableEq A]
local notation "PT" => Port (Fin 364) A
variable (s:Start A)
lemma zeroS1H (d:Fin 364→A):(zeroS1 s d).H=zeroH1 s d:=by unfold zeroS1;rw [physicalStepH];rfl
lemma zeroS2H (d:Fin 364→A):(zeroS2 s d).H=zeroH2 s d:=by unfold zeroS2;rw [physicalStepH,zeroS1H];rfl
lemma zeroS3H (d:Fin 364→A):(zeroS3 s d).H=zeroH3 s d:=by unfold zeroS3;rw [physicalStepH,zeroS2H];rfl
lemma zeroS1G (d:Fin 364→A)(k:Fin 25):(zeroS1 s d).G (Fin.cast (by decide) k)=zeroG1 s d k:=by unfold zeroS1;rw [physicalStepG];rfl
lemma zeroS2G (d:Fin 364→A)(k:Fin 22):(zeroS2 s d).G (Fin.cast (by decide) k)=zeroG2 s d k:=by
 unfold zeroS2;rw [physicalStepG]
 have h:(zeroS1 s d).G=zeroG1 s d:=funext (zeroS1G s d)
 rw [h];rfl
lemma zeroS3G (d:Fin 364→A)(k:Fin 16):(zeroS3 s d).G (Fin.cast (by decide) k)=zeroG3 s d k:=by
 unfold zeroS3;rw [physicalStepG]
 have h:(zeroS2 s d).G=zeroG2 s d:=funext (zeroS2G s d)
 rw [h];rfl
theorem zeroFoldG_eq (d:Fin 364→A):zeroFoldG s d=zeroG4 s d:=by
 funext k
 unfold zeroFoldG zeroFold;rw [physicalStepG]
 have h:(zeroS3 s d).G=zeroG3 s d:=funext (zeroS3G s d)
 rw [h];rfl
#print axioms zeroS3H
#print axioms zeroFoldG_eq
end
end AtlasD6SourceLabel
