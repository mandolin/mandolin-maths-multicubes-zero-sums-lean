import D6SourceLatePoly
import D6SourceUpperDirect
import D6SourceLowerResidue
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6SourceExactAudit AtlasD6PortMap AtlasD6UpperPhysicalMap AtlasD6FinalNormalMap AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6ActualLowerSession AtlasD6ActualFinalPoly AtlasD6WeightedUpper AtlasD6Tag1Ungarded
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6PhysicalActualELiteral
noncomputable section
def sourceUpperP:PhysicalUpper PP:=sourceUpperDirect false false 0 sourceBank rawP pQ364 sourceLateDP sourceLateYP sourceLateEP
def sourceUpperQ (v:Fin 364→ℤ):PhysicalUpper ℚ:=sourceUpperDirect false false 0 (sourceD (sourceFullBase (fun _=>1) v) v) (rawQ v) (q v)
 (lateDD (sourceD (sourceFullBase (fun _=>1) v) v) (rawQ v) (q v) (sourceStQ v).G false)
 (lateY (sourceD (sourceFullBase (fun _=>1) v) v) (rawQ v) (q v) (sourceStQ v).G false (sourceA0 (sourceFullBase (fun _=>1) v) v).a (sourceA0 (sourceFullBase (fun _=>1) v) v).b (sourceA0 (sourceFullBase (fun _=>1) v) v).c)
 (lateE (sourceD (sourceFullBase (fun _=>1) v) v) (rawQ v) (q v) (sourceStQ v).G false (sourceA0 (sourceFullBase (fun _=>1) v) v).a (sourceA0 (sourceFullBase (fun _=>1) v) v).b (sourceA0 (sourceFullBase (fun _=>1) v) v).c (sourceStQ v).H (sourceStQ v).err)
lemma evalSourceUpper (v:Fin 364→ℤ):upperMap (ev v) sourceUpperP=sourceUpperQ v:=by
 unfold sourceUpperP sourceUpperQ
 rw [sourceUpperDirect_map,sourceEvalBankFun,evalRaw,evalq,evalSourceLateD,evalSourceLateY,evalSourceLateE]
attribute [local irreducible] sourceUpperP sourceUpperQ
def sourceOutP:=outDirect sourceBank rawP sourceUpperP
def sourceOutQ (v:Fin 364→ℤ):=outDirect (sourceD (sourceFullBase (fun _=>1) v) v) (rawQ v) (sourceUpperQ v)
theorem evalSourceOut (v:Fin 364→ℤ):tupleMap (ev v) sourceOutP=sourceOutQ v:=by
 unfold sourceOutP sourceOutQ outDirect
 rw [final_map,sourceEvalBankFun,evalRaw]
 exact congrArg (outDirect (sourceD (sourceFullBase (fun _=>1) v) v) (rawQ v)) (evalSourceUpper v)
#print axioms evalSourceOut
end
end AtlasD6SourceCell
