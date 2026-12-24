import D6SourceFullRoots
import D6CleanFullBankMap
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6BasisMap AtlasD6FourCoeffMap AtlasD6G4Map AtlasD6SupportBankMap AtlasD6PolySupportFull AtlasD6PolyBankLow AtlasD6PolyPoints364 AtlasD6PolyEmbed364 AtlasD6ActualStartupValues AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6StageMap AtlasD6FirstSupportRoot AtlasD6AllSupportRoots AtlasD6ActualRoot228 AtlasD6StartupErrorPorts
open D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualUpperPorts D6Tag1ActualBasisPort D6LiteralTapes D6LiteralAdjMV D6Tag1ActualCRT D6PhysicalH0Exact
noncomputable section
local notation "PT" => Port (Fin 364) PP
def scalarSubring:Subring PP:=(algebraMap ℚ PP).range
lemma ev_scalar_reflect (v:Fin 364→ℤ):∀a∈scalarSubring,ev v a=0→a=0:=by
 intro a ha hz
 obtain ⟨c,rfl⟩:=ha
 have h:ev v (algebraMap ℚ PP c)=c:=by simp [ev]
 rw [h] at hz;subst c; simp
def sourceStageP (d:Fin 364→PP):D6Tag1PhysicalOrchestration.Stage PP 7 28 34:=
 sourceStartupStage d (.localized (uP d)) (.localized (iP d)) (.plain pQ364) (.localized (euP d)) (.localized (eiP d)) (aaP d)
lemma evalSourceStageP (v:Fin 364→ℤ)(d:Fin 364→PP):
 stageMap (ev v) (sourceStageP d)=sourceStartupStage (ev v∘d)
 (.localized (actual_u_from_lower (ev v∘d) (rawQ v) (q v) (b (v137 v)) (bU (v137 v))))
 (.localized (actual_i_from_lower (ev v∘d) (rawQ v) (q v) (b (v137 v)) (bI (v137 v)))) (.plain (q v))
 (.localized (euPort (ev v∘d) (rawQ v) (q v) (b (v137 v)) (bU (v137 v)) (eU (v137 v))))
 (.localized (eiPort (ev v∘d) (rawQ v) (q v) (b (v137 v)) (bI (v137 v)) (eI (v137 v))))
 (AA v (ev v∘d)).aa:=by
 unfold sourceStageP
 rw [sourceStartupStage_map (ev v) scalarSubring (ev_scalar_reflect v) d (.localized (uP d)) (.localized (iP d)) (.plain pQ364) (.localized (euP d)) (.localized (eiP d)) (by trivial) (by trivial) (by trivial) (by trivial)]
 simp only [cellMap,evalAaP,evalUP,evalIP,euP,eiP,eu_map,ei_map,evalRaw,evalq,evalb,evalbu,evalbi,evaleu,evalei]
 rfl
def sourceH0P (d:Fin 364→PP):Fin 7→PT:=(sourceStageP d).H
lemma evalSourceH0P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘sourceH0P d=sourceH0v v (ev v∘d):=by
 exact congrArg D6Tag1PhysicalOrchestration.Stage.H (evalSourceStageP v d)
def sourceG0P (d:Fin 364→PP):Fin 28→PT:=(sourceStageP d).G
lemma evalSourceG0P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘sourceG0P d=sourceG0v v (ev v∘d):=by
 exact congrArg D6Tag1PhysicalOrchestration.Stage.G (evalSourceStageP v d)
#print axioms evalSourceStageP
end
end AtlasD6SourceCell
