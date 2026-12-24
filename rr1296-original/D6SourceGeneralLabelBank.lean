import D6SourceGeneralLabelSupport
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6SourceUniversal AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6FourZMap AtlasD6StageMap AtlasD6UniversalStage AtlasD6SupportBankMap AtlasD6LateDMap AtlasD6FullBankMap AtlasD6G4Map D6FormalActualPorts D6Tag1ActualUpperPorts D6ActualVmat D6Tag1PhysicalOrchestration GammaActualAllFixedNat D6LiteralTapes D6PhysicalActualELiteral D6LiteralAdjMV D6PhysicalQuotient Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
variable (s:Start A)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
local notation "PA" => Port (Fin 364) A
noncomputable section
def labelG0 (d:Fin 364→A):Fin 28→PA:=(labelStage0 s x T L d).G
def labelG1 (d:Fin 364→A):Fin 25→PA:=quotTape d (n:=3) (padded (List.ofFn (dX s d 0))) (labelG0 s x T L d)
def labelG2 (d:Fin 364→A):Fin 22→PA:=quotTape d (n:=3) (padded (List.ofFn (dX s d 1))) (labelG1 s x T L d)
def labelG3 (d:Fin 364→A):Fin 16→PA:=quotTape d (n:=6) (padded (List.ofFn (dX s d 2))) (labelG2 s x T L d)
def labelG4 (d:Fin 364→A):Fin 10→PA:=quotTape d (n:=6) (padded (List.ofFn (dX s d 3))) (labelG3 s x T L d)
lemma labelG0_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘labelG0 s x T L d=labelG0 (mapStart f s) x T L (f∘d):=congrArg Stage.G (labelStage0_map s x T L f hf d)
lemma labelG1_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘labelG1 s x T L d=labelG1 (mapStart f s) x T L (f∘d):=by
 funext k;change portMap f (labelG1 s x T L d k)=_
 unfold labelG1
 rw [quot_map,AtlasD6UniversalStart.map_pad,labelG0_map s x T L f hf]
lemma labelG2_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘labelG2 s x T L d=labelG2 (mapStart f s) x T L (f∘d):=by
 funext k;change portMap f (labelG2 s x T L d k)=_
 unfold labelG2
 rw [quot_map,AtlasD6UniversalStart.map_pad,labelG1_map s x T L f hf]
lemma labelG3_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘labelG3 s x T L d=labelG3 (mapStart f s) x T L (f∘d):=by
 funext k;change portMap f (labelG3 s x T L d k)=_
 unfold labelG3
 rw [quot_map,AtlasD6UniversalStart.map_pad,labelG2_map s x T L f hf]
lemma labelG4_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):portMap f∘labelG4 s x T L d=labelG4 (mapStart f s) x T L (f∘d):=by
 funext k;change portMap f (labelG4 s x T L d k)=_
 unfold labelG4
 rw [quot_map,AtlasD6UniversalStart.map_pad,labelG3_map s x T L f hf]
def labelRoot215 (base:Fin 364→A)(j:Fin 364):A:=
 if j=215 then s.raw 215*(lead215 (labelG4 s x T L (labelDpFull s x T L base))).num+s.raw 216*s.q else base j
lemma labelRoot215_map (f:A→+*B)(hf:ScalarReflect f)(base:Fin 364→A):f∘labelRoot215 s x T L base=labelRoot215 (mapStart f s) x T L (f∘base):=by
 have h:=congrArg Port.num (lead215_map f (labelG4 s x T L (labelDpFull s x T L base)))
 rw [labelG4_map s x T L f hf,labelDpFull_map s x T L f hf] at h
 change f (lead215 (labelG4 s x T L (labelDpFull s x T L base))).num=_ at h
 funext j;unfold labelRoot215 Function.comp;split_ifs <;> simp [*,h,mapStart] <;> rfl
def labelProj (d:Fin 364→A):PA:=
 (actualSupportD d 8 (padded (List.ofFn (D0Tape d s.raw s.q (labelG4 s x T L d)))) (List.ofFn (projectionRGeneral d (labelRank x) (labelA s x T L d) (labelB s x T L d) (labelC s x T L d)))).1
lemma labelProj_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):
 portMap f (labelProj s x T L d)=labelProj (mapStart f s) x T L (f∘d):=by
 unfold labelProj
 rw [support_map,List.map_ofFn,projectionRGeneral_map,labelA_map s x T L f hf,labelB_map s x T L f hf,labelC_map s x T L f hf]
 have hd:portMap f∘D0Tape d s.raw s.q (labelG4 s x T L d)=D0Tape (f∘d) (mapStart f s).raw (mapStart f s).q (labelG4 (mapStart f s) x T L (f∘d)):=by rw [D0Tape_map,labelG4_map s x T L f hf];rfl
 rw [pad_map,hd]
def labelRoot228 (base:Fin 364→A)(j:Fin 364):A:=if j=228 then s.raw 228*(labelProj s x T L (labelDpFull s x T L base)).num+s.raw 229*s.q else base j
lemma labelRoot228_map (f:A→+*B)(hf:ScalarReflect f)(base:Fin 364→A):f∘labelRoot228 s x T L base=labelRoot228 (mapStart f s) x T L (f∘base):=by
 have h:=congrArg Port.num (labelProj_map s x T L f hf (labelDpFull s x T L base))
 rw [labelDpFull_map s x T L f hf] at h
 change f (labelProj s x T L (labelDpFull s x T L base)).num=_ at h
 funext j;unfold labelRoot228 Function.comp;split_ifs <;> simp [*,h,mapStart] <;> rfl
def labelBank:Fin 364→A:=labelDpFull s x T L (labelRoot228 s x T L (labelRoot215 s x T L (late s (fun _=>1))))
theorem labelBank_map (f:A→+*B)(hf:ScalarReflect f):f∘labelBank s x T L=labelBank (mapStart f s) x T L:=by
 unfold labelBank
 rw [labelDpFull_map s x T L f hf,labelRoot228_map s x T L f hf,labelRoot215_map s x T L f hf,map_late]
 have h:f∘(fun _:Fin 364=>(1:A))=(fun _:Fin 364=>(1:B)):=funext fun _=>map_one f
 rw [h]
#print axioms labelBank_map
end
end AtlasD6SourceLabel
