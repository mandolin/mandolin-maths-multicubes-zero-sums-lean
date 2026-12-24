import D6SourceSevenAtlas75Final
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SevenActual AtlasD6Tag1Ungarded AtlasD6SourceCell AtlasD6SourceLabel D6ActualAtlasJoin
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def atlas75FullFromGamma (i:Fin 75)(g:Quad ℤ)(h:err g=0)(v:Fin 490→ℤ):Fin 5→ℤ:=
 if hi:i.val<60 then atlas75Stage ⟨i.val,hi⟩ g h (atlas75Tail v)
 else atlas75Line ⟨i.val-60,by omega⟩ (v 0) (v 1)
theorem atlas75FullFromGamma_valid (i:Fin 75)(g:Quad ℤ)(h:err g=0)(v:Fin 490→ℤ):
 cube (atlas75FullFromGamma i g h v)=0:=by
 unfold atlas75FullFromGamma
 split_ifs with hi
 · exact atlas75Stage_valid _ _ _ _
 · exact atlas75Line_cube _ _ _
def atlas75FullActual {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):Fin 5→ℤ:=
 atlas75FullFromGamma i (atlasLiteral_v2 x T L (atlas75Gamma v)) (atlasLiteral_v2_valid φ U I W hu hi hw hw' x T L basis (atlas75Gamma v)) v
theorem atlas75FullActual_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):cube (atlas75FullActual φ U I W hu hi hw hw' x T L basis i v)=0:=
 atlas75FullFromGamma_valid i _ _ v
theorem atlas75Full_line (i:Fin 75)(g:Quad ℤ)(h:err g=0)(v:Fin 490→ℤ)(hi:¬i.val<60):
 atlas75FullFromGamma i g h v=atlas75Line ⟨i.val-60,by omega⟩ (v 0) (v 1):=by
 unfold atlas75FullFromGamma
 rw [dif_neg hi]
#print axioms atlas75FullFromGamma_valid
#print axioms atlas75FullActual_valid
#print axioms atlas75Full_line
end
end AtlasD6SourceMultiCRT
