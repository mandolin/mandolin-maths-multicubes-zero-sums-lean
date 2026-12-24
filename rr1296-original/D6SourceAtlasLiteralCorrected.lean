import D6SourceAtlasLiteralAllRaw
import D6SourceAtlasGamma364Corrected
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6Tag1Ungarded AtlasD6SourceCell AtlasD6SourceLabel D6ActualAtlasJoin
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def atlasLeaf_v2 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ)(j:Nat)(e:ℤ):Quad ℤ:=
 if hj:j<1296 then
 let i:Fin 1296:=⟨j,hj⟩
 D6AtlasNeutralActual.toQuad (actualGamma364_v2 (j==0) (x i) (T i) (L i) (D6AtlasNeutralActual.splice atlasBase v e))
 else neutral
def atlasLiteral_v2 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):Quad ℤ:=
 literal (atlasLeaf_v2 x T L v) (atlasSelector v) neutral (List.range 1296)
attribute [local irreducible] actualGamma364_v2
theorem atlasLiteral_v2_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (v:Fin 364→ℤ):err (atlasLiteral_v2 x T L v)=0:=by
 unfold atlasLiteral_v2
 apply actual_literal_valid
 · norm_num [err,neutral]
 · intro j hj
   have hj':j<1296:=List.mem_range.mp hj
   unfold atlasLeaf_v2
   rw [dif_pos hj']
   rw [err_toQuad]
   let i:Fin 1296:=⟨j,hj'⟩
   have h:=actualGamma364_v2_valid φ U I W hu hi hw hw' (j==0) (x i) (T i) (L i) (fun hz=>basis i (by simpa [i] using hz)) (D6AtlasNeutralActual.splice atlasBase v (atlasSelector v j))
   exact h
#print axioms atlasLiteral_v2_valid
end
end AtlasD6SourceMultiCRT

