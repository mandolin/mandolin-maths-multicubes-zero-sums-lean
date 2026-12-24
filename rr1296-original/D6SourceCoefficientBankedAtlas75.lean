import D6SourceCoefficientSpliceBank
import D6SourceCoefficientJointFast
import D6SourceCoefficientAtlas75Full
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6Tag1Ungarded AtlasD6SourceCell AtlasD6SourceLabel D6ActualAtlasJoin AtlasD6SevenActual
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def bankedLeaf (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (d:Vector ℤ 364)(s:Vector ℤ (prefixCap 11))(j:Nat):Quad ℤ:=
 if hj:j<1296 then
 let i:Fin 1296:=⟨j,hj⟩
 D6AtlasNeutralActual.toQuad (actualGamma364_v2 (j==0) (x i) (T i) (L i)
   (spliceBanked d (s[j]'(by exact hj))))
 else neutral
attribute [local irreducible] actualGamma364_v2
theorem bankedLeaf_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ)(j:Nat):
 bankedLeaf x T L (spliceDeltaBank v) (prefixBank v 11) j=atlasLeaf_v2 x T L v j (atlasSelector v j):=by
 unfold bankedLeaf atlasLeaf_v2
 split_ifs with h
 · have hs:=prefixBankFinal v ⟨j,h⟩
   rw [hs,spliceBanked_eq]
 · rfl
def bankedLiteral (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):Quad ℤ:=
 let d:=spliceDeltaBank v
 let s:=prefixBank v 11
 balancedFast ((List.range 1296).map (bankedLeaf x T L d s))
theorem bankedLiteral_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):
 bankedLiteral x T L v=atlasLiteral_v2 x T L v:=by
 unfold bankedLiteral atlasLiteral_v2 literal
 rw [balancedFast_eq _ (by simp),List.foldl_map]
 simp only [bankedLeaf_eq]
 rfl
theorem bankedLiteral_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (v:Fin 364→ℤ):err (bankedLiteral x T L v)=0:=by
 rw [bankedLiteral_eq]
 exact atlasLiteral_v2_valid φ U I W hu hi hw hw' x T L basis v
def bankedAtlas75 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):Fin 5→ℤ:=
 if hi':i.val<60 then
 atlas75Stage ⟨i.val,hi'⟩ (bankedLiteral x T L (atlas75Gamma v))
 (bankedLiteral_valid φ U I W hu hi hw hw' x T L basis (atlas75Gamma v)) (atlas75Tail v)
 else atlas75Line ⟨i.val-60,by omega⟩ (v 0) (v 1)
theorem bankedAtlas75_eq {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):
 bankedAtlas75 φ U I W hu hi hw hw' x T L basis i v=atlas75FullActual φ U I W hu hi hw hw' x T L basis i v:=by
 unfold bankedAtlas75 atlas75FullActual atlas75FullFromGamma
 split_ifs
 · exact atlas75Stage_congr _ (bankedLiteral_eq x T L (atlas75Gamma v)) _ _ _
 · rfl
#print axioms bankedLeaf_eq
#print axioms bankedLiteral_eq
#print axioms bankedLiteral_valid
#print axioms bankedAtlas75_eq
end
end AtlasD6SourceMultiCRT

