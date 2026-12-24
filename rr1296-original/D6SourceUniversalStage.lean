import D6SourceUniversalBank
import D6SourceUpperDirect
import D6CleanUniversalStage
set_option linter.all false
namespace AtlasD6SourceUniversal
open AtlasD6SourceExactAudit AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6UniversalStage AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6FourZMap AtlasD6FourVMap AtlasD6H0Map AtlasD6SupportBankMap AtlasD6G4Map AtlasD6FourCoeffMap AtlasD6LiftMap AtlasD6FullBankMap AtlasD6BasisMap AtlasD6StartupErrorPorts AtlasD6ActualStartupLift AtlasD6StageMap AtlasD6LiftErrorMap AtlasD6UpperLaneMap AtlasD6LateDMap AtlasD6LateYMap AtlasD6LateEMap AtlasD6ActualFinalPoly AtlasD6FinalNormalMap AtlasD6ActualIntOutput
open D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalH0Exact D6ActualVmat D6PhysicalActualELiteral D6LiteralAdjMV D6PhysicalQuotient D6Tag1ActualBasisPort D6Tag1ActualCRT D6ActualProjectedTagOne
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
variable (s:Start A)
local notation "PA" => Port (Fin 364) A
noncomputable section
def S1 (d:Fin 364→A):=physicalFibreStep d s.raw 0 (sourceS0 s d) (aPack s d) (bPack s d) (cPack s d) (packed s d 0)
def S2 (d:Fin 364→A):=physicalFibreStep d s.raw 1 (S1 s d) (aPack s d) (bPack s d) (cPack s d) (packed s d 1)
def S3 (d:Fin 364→A):=physicalFibreStep d s.raw 2 (S2 s d) (aPack s d) (bPack s d) (cPack s d) (packed s d 2)
def S4 (d:Fin 364→A):=physicalFibreStep d s.raw 3 (S3 s d) (aPack s d) (bPack s d) (cPack s d) (packed s d 3)
lemma map_S1 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):stageMap f (S1 s d)=S1 (mapStart f s) (f∘d):=by
 unfold S1
 rw [physicalFibreStep_map,map_sourceS0 s f hf,map_aPack,map_bPack,map_cPack,map_packed]
 rfl
lemma map_S2 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):stageMap f (S2 s d)=S2 (mapStart f s) (f∘d):=by
 unfold S2
 rw [physicalFibreStep_map,map_S1 s f hf,map_aPack,map_bPack,map_cPack,map_packed]
 rfl
lemma map_S3 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):stageMap f (S3 s d)=S3 (mapStart f s) (f∘d):=by
 unfold S3
 rw [physicalFibreStep_map,map_S2 s f hf,map_aPack,map_bPack,map_cPack,map_packed]
 rfl
lemma map_S4 (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A):stageMap f (S4 s d)=S4 (mapStart f s) (f∘d):=by
 unfold S4
 rw [physicalFibreStep_map,map_S3 s f hf,map_aPack,map_bPack,map_cPack,map_packed]
 rfl
def stage:Stage A 25 10 34:=S4 s (bank s)
lemma map_stage (f:A→+*B)(hf:ScalarReflect f):stageMap f (stage s)=stage (mapStart f s):=by
 unfold stage
 have H:stageMap f (S4 s (bank s):Stage A 25 10 34)=(S4 (mapStart f s) (f∘bank s):Stage B 25 10 34):=map_S4 s f hf (bank s)
 rw [map_bank s f hf] at H
 exact H
attribute [local irreducible] stage AtlasD6SourceUniversal.bank
def lateD:=lateDD (bank s) s.raw s.q (stage s).G false
def lateYY:=lateY (bank s) s.raw s.q (stage s).G false (aPack s (bank s)) (bPack s (bank s)) (cPack s (bank s))
def lateEE:=lateE (bank s) s.raw s.q (stage s).G false (aPack s (bank s)) (bPack s (bank s)) (cPack s (bank s)) (stage s).H (stage s).err
lemma map_lateD (f:A→+*B)(hf:ScalarReflect f):portMap f∘lateD s=lateD (mapStart f s):=by
 unfold lateD
 rw [lateDD_map,map_bank s f hf]
 rw [show portMap f∘(stage s).G=(stage (mapStart f s)).G from congrArg (fun x:Stage B 25 10 34=>x.G) (map_stage s f hf)]
 rfl
lemma map_lateYY (f:A→+*B)(hf:ScalarReflect f):portMap f∘lateYY s=lateYY (mapStart f s):=by
 unfold lateYY
 rw [lateY_map,map_aPack,map_bPack,map_cPack,map_bank s f hf]
 rw [show portMap f∘(stage s).G=(stage (mapStart f s)).G from congrArg (fun x:Stage B 25 10 34=>x.G) (map_stage s f hf)]
 rfl
lemma map_lateEE (f:A→+*B)(hf:ScalarReflect f):portMap f∘lateEE s=lateEE (mapStart f s):=by
 unfold lateEE
 rw [lateE_map,map_aPack,map_bPack,map_cPack,map_bank s f hf]
 rw [show portMap f∘(stage s).G=(stage (mapStart f s)).G from congrArg (fun x:Stage B 25 10 34=>x.G) (map_stage s f hf)]
 have hh:portMap f∘(stage s).H=(stage (mapStart f s)).H:=congrArg (fun x:Stage B 25 10 34=>x.H) (map_stage s f hf)
 have he:portMap f∘(stage s).err=(stage (mapStart f s)).err:=congrArg (fun x:Stage B 25 10 34=>x.err) (map_stage s f hf)
 rw [hh,he]
 rfl
def out:=outDirect (bank s) s.raw (sourceUpperDirect false false 0 (bank s) s.raw s.q (lateD s) (lateYY s) (lateEE s))
theorem map_out (f:A→+*B)(hf:ScalarReflect f):tupleMap f (out s)=out (mapStart f s):=by
 unfold out
 rw [outDirect_map,sourceUpperDirect_map,map_lateD s f hf,map_lateYY s f hf,map_lateEE s f hf,map_bank s f hf]
 rfl

#print axioms map_out
end
end AtlasD6SourceUniversal
