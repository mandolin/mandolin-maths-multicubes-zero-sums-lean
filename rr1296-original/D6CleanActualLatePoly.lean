import D6CleanActualStagePoly
namespace AtlasD6ActualLatePoly
open AtlasD6PortMap AtlasD6FullBankMap AtlasD6GenericGuard AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualStagePoly AtlasD6StageMap AtlasD6LateDMap AtlasD6LateYMap AtlasD6LateEMap AtlasD6ActualFourFold AtlasD6AllActualRoots AtlasD6ActualRoot228 AtlasD6ActualStartupSession AtlasD6ActualLowerSession D6FormalActualPorts D6PhysicalActualELiteral
noncomputable section
def baseOne:Fin 364→PP:=fun _=>1
def lateBaseP:Fin 364→PP:=root228P (root215P (lateP baseOne))
def bankP:Fin 364→PP:=dpFull lateBaseP
lemma evalBase (v:Fin 364→ℤ):ev v∘lateBaseP=fullBase (fun _=>1) v:=by
 unfold lateBaseP fullBase baseOne
 rw [evRoot228,evRoot215,evLate]
 have h:(ev v∘(fun _:Fin 364=>(1:PP)))=(fun _:Fin 364=>(1:ℚ)):=funext (fun _=>map_one (ev v))
 rw [h]
lemma evalBank (v:Fin 364→ℤ):ev v∘bankP=d (fullBase (fun _=>1) v) v:=by
 rw [bankP,evDpFull,evalBase]
def stP:D6Tag1PhysicalOrchestration.Stage PP 25 10 34:=S4P bankP
def stQ (v:Fin 364→ℤ):D6Tag1PhysicalOrchestration.Stage ℚ 25 10 34:=S4 (fullBase (fun _=>1) v) v
lemma evalStage (v:Fin 364→ℤ):stageMap (ev v) stP=stQ v:=by
 have h:=evS4P v lateBaseP bankP (evDpFull v lateBaseP)
 rw [evalBase] at h
 exact h
attribute [local irreducible] stP stQ
def lateDP:=lateDD bankP rawP pQ364 stP.G false
def lateYP:=lateY bankP rawP pQ364 stP.G false (Ap bankP) (Bp bankP) (Cp bankP)
def lateEP:=lateE bankP rawP pQ364 stP.G false (Ap bankP) (Bp bankP) (Cp bankP) stP.H stP.err
lemma evalLateD (v:Fin 364→ℤ):
 portMap (ev v)∘lateDP=lateDD (d (fullBase (fun _=>1) v) v) (rawQ v) (q v) (stQ v).G false:=by
 rw [lateDP,lateDD_map,evalRaw,evalq,evalBank]
 rw [show portMap (ev v)∘stP.G=(stQ v).G from congrArg (fun s:D6Tag1PhysicalOrchestration.Stage ℚ 25 10 34=>s.G) (evalStage v)]
lemma evalLateY (v:Fin 364→ℤ):
 portMap (ev v)∘lateYP=lateY (d (fullBase (fun _=>1) v) v) (rawQ v) (q v) (stQ v).G false
 (A0 (fullBase (fun _=>1) v) v).a (A0 (fullBase (fun _=>1) v) v).b (A0 (fullBase (fun _=>1) v) v).c:=by
 rw [lateYP,lateY_map,evalAp,evalBp,evalCp,evalRaw,evalq,evalBank]
 rw [show portMap (ev v)∘stP.G=(stQ v).G from congrArg (fun s:D6Tag1PhysicalOrchestration.Stage ℚ 25 10 34=>s.G) (evalStage v)]
 rfl
theorem evalLateE (v:Fin 364→ℤ):
 portMap (ev v)∘lateEP=lateE (d (fullBase (fun _=>1) v) v) (rawQ v) (q v) (stQ v).G false
 (A0 (fullBase (fun _=>1) v) v).a (A0 (fullBase (fun _=>1) v) v).b (A0 (fullBase (fun _=>1) v) v).c (stQ v).H (stQ v).err:=by
 rw [lateEP,lateE_map,evalAp,evalBp,evalCp,evalRaw,evalq,evalBank]
 rw [show portMap (ev v)∘stP.G=(stQ v).G from congrArg (fun s:D6Tag1PhysicalOrchestration.Stage ℚ 25 10 34=>s.G) (evalStage v)]
 have hh:portMap (ev v)∘stP.H=(stQ v).H:=congrArg (fun s:D6Tag1PhysicalOrchestration.Stage ℚ 25 10 34=>s.H) (evalStage v)
 have he:portMap (ev v)∘stP.err=(stQ v).err:=congrArg (fun s:D6Tag1PhysicalOrchestration.Stage ℚ 25 10 34=>s.err) (evalStage v)
 rw [AA_eq]
 exact congrArg₂ (fun (h:Fin 25→Port (Fin 364) ℚ)(e:Fin 34→Port (Fin 364) ℚ)=>lateE (d (fullBase (fun _=>1) v) v) (rawQ v) (q v) (stQ v).G false (AA v (d (fullBase (fun _=>1) v) v)).a (AA v (d (fullBase (fun _=>1) v) v)).b (AA v (d (fullBase (fun _=>1) v) v)).c h e) hh he
#print axioms evalLateE
end
end AtlasD6ActualLatePoly


