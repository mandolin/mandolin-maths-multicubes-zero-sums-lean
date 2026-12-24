import D6SourceGenericGuard
import D6SourceFourFold
import D6CleanActualStagePoly
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6FourZMap AtlasD6SupportBankMap AtlasD6FullBankMap AtlasD6G4Map AtlasD6LateYMap AtlasD6StageMap AtlasD6LiftErrorMap AtlasD6UpperLaneMap AtlasD6FourVMap AtlasD6LiftMap AtlasD6PolyPoints364 AtlasD6PolyEmbed364 AtlasD6ActualStagePoly AtlasD6ActualFibreInputs AtlasD6ActualInitialResidual AtlasD6ActualStartupValues AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6ActualLowerProduct AtlasD6ActualRoot228 AtlasD6StartupErrorPorts
open D6PhysicalH0Exact D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6ActualVmat D6ActualProjectedTagOne
noncomputable section
local notation "PT" => Port (Fin 364) PP
lemma evSourceS0P (v:Fin 364→ℤ)(base:Fin 364→PP)(dp:Fin 364→PP)(h:ev v∘dp=sourceD (ev v∘base) v):
 stageMap (ev v) (sourceStageP dp)=sourceS0 (ev v∘base) v:=by
 rw [evalSourceStageP,h]
 rfl
lemma evalSourcePacked (v:Fin 364→ℤ)(base:Fin 364→PP)(dp:Fin 364→PP)(j:Fin 4)(h:ev v∘dp=sourceD (ev v∘base) v):
 rawFibreMap (ev v) (packedP dp j)=fibre (sourceB (ev v∘base) v) v j:=by
 apply rawFibre_ext
 · funext k
   have hh:=fourD_map (ev v) dp rawP pQ364 pointsP j (Fin.cast (by have := width_pos_tag1 j; omega) k)
   rw [evalRaw,evalq,points_map,h] at hh
   exact hh
 · have hu:=actual_uLane_map (ev v) dp rawP pQ364 pointsP (uP dp) (iP dp)
   rw [evalRaw,evalq,points_map,evalUP,evalIP,h] at hu
   funext k
   simp only [rawFibreMap,packedP,fibre,realPackedFibre,actual_u,actual_i,Function.comp_apply]
   exact congrFun (congrFun hu j) (Fin.cast (by have := width_pos_tag1 j; omega) k)
 · funext k
   have hh:=fourZ_map (ev v) dp rawP pQ364 pointsP j (Fin.cast (by have := width_pos_tag1 j; omega) k)
   rw [evalRaw,evalq,points_map,h] at hh
   exact hh
 · funext k
   have hh:=fourV_map (ev v) dp rawP pQ364 pointsP j (Fin.cast (by have := width_pos_tag1 j; omega) k)
   rw [evalRaw,evalq,points_map,h] at hh
   exact hh
def sourceS1P (d:Fin 364→PP):=physicalFibreStep d rawP 0 (sourceStageP d) (Ap d) (Bp d) (Cp d) (packedP d 0)
def sourceS2P (d:Fin 364→PP):=physicalFibreStep d rawP 1 (sourceS1P d) (Ap d) (Bp d) (Cp d) (packedP d 1)
def sourceS3P (d:Fin 364→PP):=physicalFibreStep d rawP 2 (sourceS2P d) (Ap d) (Bp d) (Cp d) (packedP d 2)
def sourceS4P (d:Fin 364→PP):=physicalFibreStep d rawP 3 (sourceS3P d) (Ap d) (Bp d) (Cp d) (packedP d 3)
lemma evSourceS1P (v:Fin 364→ℤ)(base:Fin 364→PP)(dp:Fin 364→PP)(h:ev v∘dp=sourceD (ev v∘base) v):
 stageMap (ev v) (sourceS1P dp)=sourceS1 (ev v∘base) v:=by
 unfold sourceS1P
 rw [physicalFibreStep_map,evSourceS0P v base dp h,evalAp,evalBp,evalCp,evalSourcePacked v base dp 0 h,evalRaw,h]
 rfl
lemma evSourceS2P (v:Fin 364→ℤ)(base:Fin 364→PP)(dp:Fin 364→PP)(h:ev v∘dp=sourceD (ev v∘base) v):
 stageMap (ev v) (sourceS2P dp)=sourceS2 (ev v∘base) v:=by
 unfold sourceS2P
 rw [physicalFibreStep_map,evSourceS1P v base dp h,evalAp,evalBp,evalCp,evalSourcePacked v base dp 1 h,evalRaw,h]
 rfl
lemma evSourceS3P (v:Fin 364→ℤ)(base:Fin 364→PP)(dp:Fin 364→PP)(h:ev v∘dp=sourceD (ev v∘base) v):
 stageMap (ev v) (sourceS3P dp)=sourceS3 (ev v∘base) v:=by
 unfold sourceS3P
 rw [physicalFibreStep_map,evSourceS2P v base dp h,evalAp,evalBp,evalCp,evalSourcePacked v base dp 2 h,evalRaw,h]
 rfl
theorem evSourceS4P (v:Fin 364→ℤ)(base:Fin 364→PP)(dp:Fin 364→PP)(h:ev v∘dp=sourceD (ev v∘base) v):
 stageMap (ev v) (sourceS4P dp)=sourceS4 (ev v∘base) v:=by
 unfold sourceS4P
 rw [physicalFibreStep_map,evSourceS3P v base dp h,evalAp,evalBp,evalCp,evalSourcePacked v base dp 3 h,evalRaw,h]
 rfl

#print axioms evSourceS4P
end
end AtlasD6SourceCell
