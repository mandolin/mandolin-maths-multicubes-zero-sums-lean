import D6SourceFourPoly
import D6CleanActualLatePoly
namespace AtlasD6SourceCell
open AtlasD6PortMap AtlasD6FullBankMap AtlasD6GenericGuard AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualStagePoly AtlasD6StageMap AtlasD6LateDMap AtlasD6LateYMap AtlasD6LateEMap AtlasD6ActualFourFold AtlasD6AllActualRoots AtlasD6ActualRoot228 AtlasD6ActualStartupSession AtlasD6ActualLowerSession D6FormalActualPorts D6PhysicalActualELiteral
noncomputable section
def sourceBaseP:Fin 364→PP:=sourceRoot228P (sourceRoot215P (lateP (fun _=>1)))
lemma sourceEvalBase (v:Fin 364→ℤ):ev v∘sourceBaseP=sourceFullBase (fun _=>1) v:=by
 unfold sourceBaseP sourceFullBase
 rw [evSourceRoot228,evSourceRoot215,evLate]
 have h:(ev v∘(fun _:Fin 364=>(1:PP)))=(fun _:Fin 364=>(1:ℚ)):=funext (fun _=>map_one (ev v))
 rw [h]
lemma sourceEvalBankFun (v:Fin 364→ℤ):ev v∘sourceBank=sourceD (sourceFullBase (fun _=>1) v) v:=funext (evalSourceBank v)
def sourceStP:D6Tag1PhysicalOrchestration.Stage PP 25 10 34:=sourceS4P sourceBank
def sourceStQ (v:Fin 364→ℤ):D6Tag1PhysicalOrchestration.Stage ℚ 25 10 34:=sourceS4 (sourceFullBase (fun _=>1) v) v
lemma evalSourceStage (v:Fin 364→ℤ):stageMap (ev v) sourceStP=sourceStQ v:=by
 have h:=evSourceS4P v sourceBaseP sourceBank (evSourceDpFull v sourceBaseP)
 rw [sourceEvalBase] at h
 exact h
attribute [local irreducible] sourceStP sourceStQ
def sourceLateDP:=lateDD sourceBank rawP pQ364 sourceStP.G false
def sourceLateYP:=lateY sourceBank rawP pQ364 sourceStP.G false (Ap sourceBank) (Bp sourceBank) (Cp sourceBank)
def sourceLateEP:=lateE sourceBank rawP pQ364 sourceStP.G false (Ap sourceBank) (Bp sourceBank) (Cp sourceBank) sourceStP.H sourceStP.err
lemma evalSourceLateD (v:Fin 364→ℤ):
 portMap (ev v)∘sourceLateDP=lateDD (sourceD (sourceFullBase (fun _=>1) v) v) (rawQ v) (q v) (sourceStQ v).G false:=by
 rw [sourceLateDP,lateDD_map,evalRaw,evalq,sourceEvalBankFun]
 rw [show portMap (ev v)∘sourceStP.G=(sourceStQ v).G from congrArg (fun s:D6Tag1PhysicalOrchestration.Stage ℚ 25 10 34=>s.G) (evalSourceStage v)]
lemma evalSourceLateY (v:Fin 364→ℤ):
 portMap (ev v)∘sourceLateYP=lateY (sourceD (sourceFullBase (fun _=>1) v) v) (rawQ v) (q v) (sourceStQ v).G false
 (sourceA0 (sourceFullBase (fun _=>1) v) v).a (sourceA0 (sourceFullBase (fun _=>1) v) v).b (sourceA0 (sourceFullBase (fun _=>1) v) v).c:=by
 rw [sourceLateYP,lateY_map,evalAp,evalBp,evalCp,evalRaw,evalq,sourceEvalBankFun]
 rw [show portMap (ev v)∘sourceStP.G=(sourceStQ v).G from congrArg (fun s:D6Tag1PhysicalOrchestration.Stage ℚ 25 10 34=>s.G) (evalSourceStage v)]
 rfl
theorem evalSourceLateE (v:Fin 364→ℤ):
 portMap (ev v)∘sourceLateEP=lateE (sourceD (sourceFullBase (fun _=>1) v) v) (rawQ v) (q v) (sourceStQ v).G false
 (sourceA0 (sourceFullBase (fun _=>1) v) v).a (sourceA0 (sourceFullBase (fun _=>1) v) v).b (sourceA0 (sourceFullBase (fun _=>1) v) v).c (sourceStQ v).H (sourceStQ v).err:=by
 rw [sourceLateEP,lateE_map,evalAp,evalBp,evalCp,evalRaw,evalq,sourceEvalBankFun]
 rw [show portMap (ev v)∘sourceStP.G=(sourceStQ v).G from congrArg (fun s:D6Tag1PhysicalOrchestration.Stage ℚ 25 10 34=>s.G) (evalSourceStage v)]
 have hh:portMap (ev v)∘sourceStP.H=(sourceStQ v).H:=congrArg (fun s:D6Tag1PhysicalOrchestration.Stage ℚ 25 10 34=>s.H) (evalSourceStage v)
 have he:portMap (ev v)∘sourceStP.err=(sourceStQ v).err:=congrArg (fun s:D6Tag1PhysicalOrchestration.Stage ℚ 25 10 34=>s.err) (evalSourceStage v)
 rw [sourceA0_eq]
 exact congrArg₂ (fun (h:Fin 25→Port (Fin 364) ℚ)(e:Fin 34→Port (Fin 364) ℚ)=>lateE (sourceD (sourceFullBase (fun _=>1) v) v) (rawQ v) (q v) (sourceStQ v).G false (AA v (sourceD (sourceFullBase (fun _=>1) v) v)).a (AA v (sourceD (sourceFullBase (fun _=>1) v) v)).b (AA v (sourceD (sourceFullBase (fun _=>1) v) v)).c h e) hh he
#print axioms evalSourceLateE
end
end AtlasD6SourceCell



