import D6SourceZeroTagOutputMap
import D6SourceZeroTagLowerPhase
import D6SourceGeneralLabelLowerPhase
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6SourceUniversal AtlasD6PortMap AtlasD6PortOpsMap AtlasD6ActualLowerSession
open D6FormalActualPorts GammaActualAllFixedNat D6PhysicalActualELiteral Polynomial
noncomputable section
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
variable (s:Start A)(z:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
def mixedBank:Fin 364→A:=if z then zeroBank s else labelBank s x T L
def mixedLateD (d:Fin 364→A)(negate:Bool):=if z then zeroLateD s d negate else labelLateD s x T L d negate
def mixedLateY (d:Fin 364→A)(negate:Bool):=if z then zeroLateY s d negate else labelLateY s x T L d negate
def mixedLateE (d:Fin 364→A)(negate:Bool):=if z then zeroLateE s d negate else labelLateE s x T L d negate
lemma mixedBank_map (f:A→+*B)(hf:ScalarReflect f):f∘mixedBank s z x T L=mixedBank (mapStart f s) z x T L:=by
 cases z <;> simp only [mixedBank,Bool.false_eq_true,if_false,if_true] 
 · exact labelBank_map s x T L f hf
 · exact zeroBank_map s f
lemma mixedLateD_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A)(n:Bool):
 portMap f∘mixedLateD s z x T L d n=mixedLateD (mapStart f s) z x T L (f∘d) n:=by
 cases z <;> simp only [mixedLateD,Bool.false_eq_true,if_false,if_true] 
 · exact labelLateD_map s x T L f hf d n
 · exact zeroLateD_map s f d n
lemma mixedLateY_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A)(n:Bool):
 portMap f∘mixedLateY s z x T L d n=mixedLateY (mapStart f s) z x T L (f∘d) n:=by
 cases z <;> simp only [mixedLateY,Bool.false_eq_true,if_false,if_true] 
 · exact labelLateY_map s x T L f hf d n
 · exact zeroLateY_map s f d n
lemma mixedLateE_map (f:A→+*B)(hf:ScalarReflect f)(d:Fin 364→A)(n:Bool):
 portMap f∘mixedLateE s z x T L d n=mixedLateE (mapStart f s) z x T L (f∘d) n:=by
 cases z <;> simp only [mixedLateE,Bool.false_eq_true,if_false,if_true] 
 · exact labelLateE_map s x T L f hf d n
 · exact zeroLateE_map s f d n
#print axioms mixedBank_map
#print axioms mixedLateE_map
end
end AtlasD6SourceLabel
