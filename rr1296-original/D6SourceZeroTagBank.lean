import D6SourceZeroTagSupport
import D6SourceZeroTagStartMap
import D6SourceGeneralLabelBank
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6SourceUniversal AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6FourZMap AtlasD6StageMap AtlasD6UniversalStage AtlasD6SupportBankMap AtlasD6LateDMap AtlasD6FullBankMap AtlasD6G4Map D6FormalActualPorts D6Tag1ActualUpperPorts D6ActualVmat D6Tag1PhysicalOrchestration GammaActualAllFixedNat D6LiteralTapes D6PhysicalActualELiteral D6LiteralAdjMV D6PhysicalQuotient Matrix
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
variable (s:Start A)
local notation "PA" => Port (Fin 364) A
noncomputable section

def zeroG1 (d:Fin 364→A):Fin 25→PA:=quotTape d (n:=3) (padded (List.ofFn (dX s d 0))) (zeroNorm d (zeroAA s d))
def zeroG2 (d:Fin 364→A):Fin 22→PA:=quotTape d (n:=3) (padded (List.ofFn (dX s d 1))) (zeroG1 s d)
def zeroG3 (d:Fin 364→A):Fin 16→PA:=quotTape d (n:=6) (padded (List.ofFn (dX s d 2))) (zeroG2 s d)
def zeroG4 (d:Fin 364→A):Fin 10→PA:=quotTape d (n:=6) (padded (List.ofFn (dX s d 3))) (zeroG3 s d)
lemma zeroG1_map (f:A→+*B)(d:Fin 364→A):portMap f∘zeroG1 s d=zeroG1 (mapStart f s) (f∘d):=by
 funext k;change portMap f (zeroG1 s d k)=_
 unfold zeroG1
 rw [quot_map,AtlasD6UniversalStart.map_pad,zeroG0_map s f]
lemma zeroG2_map (f:A→+*B)(d:Fin 364→A):portMap f∘zeroG2 s d=zeroG2 (mapStart f s) (f∘d):=by
 funext k;change portMap f (zeroG2 s d k)=_
 unfold zeroG2
 rw [quot_map,AtlasD6UniversalStart.map_pad,zeroG1_map s f]
lemma zeroG3_map (f:A→+*B)(d:Fin 364→A):portMap f∘zeroG3 s d=zeroG3 (mapStart f s) (f∘d):=by
 funext k;change portMap f (zeroG3 s d k)=_
 unfold zeroG3
 rw [quot_map,AtlasD6UniversalStart.map_pad,zeroG2_map s f]
lemma zeroG4_map (f:A→+*B)(d:Fin 364→A):portMap f∘zeroG4 s d=zeroG4 (mapStart f s) (f∘d):=by
 funext k;change portMap f (zeroG4 s d k)=_
 unfold zeroG4
 rw [quot_map,AtlasD6UniversalStart.map_pad,zeroG3_map s f]
def zeroRoot215 (base:Fin 364→A)(j:Fin 364):A:=
 if j=215 then s.raw 215*(lead215 (zeroG4 s (zeroDpFull s base))).num+s.raw 216*s.q else base j
lemma zeroRoot215_map (f:A→+*B)(base:Fin 364→A):f∘zeroRoot215 s base=zeroRoot215 (mapStart f s) (f∘base):=by
 have h:=congrArg Port.num (lead215_map f (zeroG4 s (zeroDpFull s base)))
 rw [zeroG4_map s f,zeroDpFull_map s f] at h
 change f (lead215 (zeroG4 s (zeroDpFull s base))).num=_ at h
 funext j;unfold zeroRoot215 Function.comp;split_ifs <;> simp [*,h,mapStart] <;> rfl
def zeroProj (d:Fin 364→A):PA:=
 (actualSupportD d 8 (padded (List.ofFn (D0Tape d s.raw s.q (zeroG4 s d)))) (List.ofFn (projectionRGeneral d 6 (zeroA (zeroAA s d)) (zeroB (zeroAA s d)) (zeroC (zeroAA s d))))).1
lemma zeroProj_map (f:A→+*B)(d:Fin 364→A):
 portMap f (zeroProj s d)=zeroProj (mapStart f s) (f∘d):=by
 unfold zeroProj
 rw [support_map,List.map_ofFn,projectionRGeneral_map,zeroA_map s f,zeroB_map s f,zeroC_map s f]
 have hd:portMap f∘D0Tape d s.raw s.q (zeroG4 s d)=D0Tape (f∘d) (mapStart f s).raw (mapStart f s).q (zeroG4 (mapStart f s) (f∘d)):=by rw [D0Tape_map,zeroG4_map s f];rfl
 rw [pad_map,hd]
def zeroRoot228 (base:Fin 364→A)(j:Fin 364):A:=if j=228 then s.raw 228*(zeroProj s (zeroDpFull s base)).num+s.raw 229*s.q else base j
lemma zeroRoot228_map (f:A→+*B)(base:Fin 364→A):f∘zeroRoot228 s base=zeroRoot228 (mapStart f s) (f∘base):=by
 have h:=congrArg Port.num (zeroProj_map s f (zeroDpFull s base))
 rw [zeroDpFull_map s f] at h
 change f (zeroProj s (zeroDpFull s base)).num=_ at h
 funext j;unfold zeroRoot228 Function.comp;split_ifs <;> simp [*,h,mapStart] <;> rfl
def zeroBank:Fin 364→A:=zeroDpFull s (zeroRoot228 s (zeroRoot215 s (late s (fun _=>1))))
theorem zeroBank_map (f:A→+*B):f∘zeroBank s=zeroBank (mapStart f s):=by
 unfold zeroBank
 rw [zeroDpFull_map s f,zeroRoot228_map s f,zeroRoot215_map s f,map_late]
 have h:f∘(fun _:Fin 364=>(1:A))=(fun _:Fin 364=>(1:B)):=funext fun _=>map_one f
 rw [h]
#print axioms zeroBank_map
end
end AtlasD6SourceLabel

