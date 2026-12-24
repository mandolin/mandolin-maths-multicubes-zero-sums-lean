import D6SourceSupportPoly
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6BasisMap AtlasD6FourCoeffMap AtlasD6G4Map AtlasD6FullBankMap AtlasD6SupportBankMap AtlasD6PolySupportFull AtlasD6PolyBankLow AtlasD6PolyPoints364 AtlasD6PolyEmbed364 AtlasD6ActualStartupValues AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6ActualRoot228 AtlasD6ActualLateSimpleRoots
open D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualUpperPorts D6Tag1ActualBasisPort D6LiteralTapes D6LiteralAdjMV D6Tag1ActualCRT D6PhysicalQuotient
noncomputable section
local notation "PT" => Port (Fin 364) PP
def sourceG1P (d:Fin 364→PP):Fin 25→PT:=quotTape d (n:=3) (padded (List.ofFn (dPX d 0))) (sourceG0P d)
def sourceG2P (d:Fin 364→PP):Fin 22→PT:=quotTape d (n:=3) (padded (List.ofFn (dPX d 1))) (sourceG1P d)
def sourceG3P (d:Fin 364→PP):Fin 16→PT:=quotTape d (n:=6) (padded (List.ofFn (dPX d 2))) (sourceG2P d)
def sourceG4P (d:Fin 364→PP):Fin 10→PT:=quotTape d (n:=6) (padded (List.ofFn (dPX d 3))) (sourceG3P d)
lemma evalSourceG1P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘sourceG1P d=sourceG1v v (ev v∘d) :=by
 funext k;change portMap (ev v) (sourceG1P d k)=_
 unfold sourceG1P
 rw [quot_map,AtlasD6G4Map.evalPad,evalSourceG0P];rfl
lemma evalSourceG2P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘sourceG2P d=sourceG2v v (ev v∘d) :=by
 funext k;change portMap (ev v) (sourceG2P d k)=_
 unfold sourceG2P
 rw [quot_map,AtlasD6G4Map.evalPad,evalSourceG1P];rfl
lemma evalSourceG3P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘sourceG3P d=sourceG3v v (ev v∘d) :=by
 funext k;change portMap (ev v) (sourceG3P d k)=_
 unfold sourceG3P
 rw [quot_map,AtlasD6G4Map.evalPad,evalSourceG2P];rfl
theorem evalSourceG4P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘sourceG4P d=sourceG4v v (ev v∘d) :=by
 funext k;change portMap (ev v) (sourceG4P d k)=_
 unfold sourceG4P
 rw [quot_map,AtlasD6G4Map.evalPad,evalSourceG3P];rfl

def sourceDpFull (base:Fin 364→PP):Fin 364→PP:=dbankP (sourceAllSupportP base)
lemma evSourceDpFull (v:Fin 364→ℤ)(base:Fin 364→PP):
 ev v∘sourceDpFull base=sourceD (ev v∘base) v:=by
 unfold sourceDpFull sourceD
 rw [evalDbank,evalSourceAllSupport]
def sourceRoot215P (base:Fin 364→PP)(i:Fin 364):PP:=
 if i=215 then rawP 215*(lead215 (sourceG4P (sourceDpFull base))).num+rawP 216*pQ364 else base i
lemma evSourceRoot215 (v:Fin 364→ℤ)(base:Fin 364→PP):
 ev v∘sourceRoot215P base=sourceBase215 (ev v∘base) v:=by
 have hl:=congrArg Port.num (lead215_map (ev v) (sourceG4P (sourceDpFull base)))
 rw [evalSourceG4P,evSourceDpFull] at hl
 change ev v (lead215 (sourceG4P (sourceDpFull base))).num=_ at hl
 funext j
 simp only [Function.comp_apply,sourceRoot215P,sourceBase215]
 split_ifs <;> simp [hl,sourceLead215,evalq,show ∀j,ev v (rawP j)=rawQ v j from congrFun (evalRaw v)]

def sourceProjP (d:Fin 364→PP):PT:=(actualSupportD d 8 (padded (List.ofFn (D0Tape d rawP pQ364 (sourceG4P d)))) (List.ofFn (projectionR d (Ap d) (Bp d) (Cp d)))).1
lemma evalSourceProj (v:Fin 364→ℤ)(d:Fin 364→PP):
 portMap (ev v) (sourceProjP d)=sourceProj228 v (ev v∘d):=by
 unfold sourceProjP sourceProj228
 rw [support_map,List.map_ofFn,projection_map,evalAp,evalBp,evalCp]
 have hd:portMap (ev v)∘D0Tape d rawP pQ364 (sourceG4P d)=D0Tape (ev v∘d) (rawQ v) (q v) (sourceG4v v (ev v∘d)):=by
   rw [D0Tape_map,evalRaw,evalq,evalSourceG4P]
 have hp:portMap (ev v)∘padded (List.ofFn (D0Tape d rawP pQ364 (sourceG4P d)))=padded (List.ofFn (D0Tape (ev v∘d) (rawQ v) (q v) (sourceG4v v (ev v∘d)))):=by
   funext j;rw [Function.comp_apply,padded_map,List.map_ofFn,hd]
 rw [hp]
def sourceRoot228P (base:Fin 364→PP)(i:Fin 364):PP:=
 if i=228 then rawP 228*(sourceProjP (sourceDpFull base)).num+rawP 229*pQ364 else base i
lemma evSourceRoot228 (v:Fin 364→ℤ)(base:Fin 364→PP):
 ev v∘sourceRoot228P base=sourceBase228 (ev v∘base) v:=by
 have hp:=congrArg Port.num (evalSourceProj v (sourceDpFull base))
 rw [evSourceDpFull] at hp
 change ev v (sourceProjP (sourceDpFull base)).num=_ at hp
 funext j
 simp only [Function.comp_apply,sourceRoot228P,sourceBase228]
 split_ifs <;> simp [hp,evalq,show ∀j,ev v (rawP j)=rawQ v j from congrFun (evalRaw v)]
def sourceFullBankP (base:Fin 364→PP):Fin 364→PP:=sourceDpFull (sourceRoot228P (sourceRoot215P (lateP base)))
theorem evalSourceFullBank (v:Fin 364→ℤ)(base:Fin 364→PP):
 ev v∘sourceFullBankP base=sourceD (sourceFullBase (ev v∘base) v) v:=by
 unfold sourceFullBankP sourceFullBase
 rw [evSourceDpFull,evSourceRoot228,evSourceRoot215,evLate]

#print axioms evalSourceFullBank
end
end AtlasD6SourceCell
