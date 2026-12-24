import D6SourceCoefficientExplicitStartup22
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6ActualIntegerAllInputs AtlasD6ActualIntOutput AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst AtlasD6PolyEmbed364 AtlasD6PolyPoints364 AtlasD6FourMap D6ActualAtlasJoin AtlasD6SevenActual
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def atlasLeafFromStartup (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(j:Nat):Quad LocalPI:=
 if h:j<1296 then
   let i:Fin 1296:=⟨j,h⟩
   tupleQuad (tupleMap (spliceSubst (selectorP j)) (gamma364FromStartup (j==0) (x i) (T i) (L i)))
 else neutral
attribute [local irreducible] gamma364FromStartup gamma364CoeffExplicit
theorem atlasLeafFromStartup_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(j:Nat):
 atlasLeafFromStartup x T L j=atlasLeafExplicit x T L j:=by
 unfold atlasLeafFromStartup atlasLeafExplicit
 split_ifs with h
 · dsimp only
   rw [gamma364FromStartup_eq]
 · rfl
def atlasLiteralFromStartup (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout):Quad LocalPI:=
 (List.range 1296).foldl (fun r j=>joint r (atlasLeafFromStartup x T L j)) neutral
theorem atlasLiteralFromStartup_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout):
 atlasLiteralFromStartup x T L=atlasLiteralExplicit x T L:=by
 unfold atlasLiteralFromStartup atlasLiteralExplicit
 simp only [atlasLeafFromStartup_eq]
def atlasGammaFromStartup490 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout):Quad AtlasPI490:=
 quadMap gammaPackSubst (atlasLiteralFromStartup x T L)
theorem atlasGammaFromStartup490_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout):
 atlasGammaFromStartup490 x T L=atlasGammaExplicit490 x T L:=by
 unfold atlasGammaFromStartup490 atlasGammaExplicit490
 rw [atlasLiteralFromStartup_eq]
attribute [local irreducible] atlasGammaFromStartup490 atlasGammaExplicit490
theorem atlasGammaFromStartup490_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k)):
 err (atlasGammaFromStartup490 x T L)=0:=by
 rw [atlasGammaFromStartup490_eq]
 exact atlasGammaExplicit490_valid φ U I W hu hi hw hw' x T L basis
theorem atlas75ExplicitFromG_congr {G H:Quad AtlasPI490}(e:G=H)(hG:err G=0)(hH:err H=0)(i:Fin 75):
 atlas75ExplicitFromG G hG i=atlas75ExplicitFromG H hH i:=by subst H;rfl
def atlas75FullFromStartupExplicit {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75):Fin 5→AtlasPI490:=
 atlas75ExplicitFromG (atlasGammaFromStartup490 x T L) (atlasGammaFromStartup490_valid φ U I W hu hi hw hw' x T L basis) i
theorem atlas75FullFromStartupExplicit_eq {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75):atlas75FullFromStartupExplicit φ U I W hu hi hw hw' x T L basis i=atlas75FullExplicit φ U I W hu hi hw hw' x T L basis i:=by
 unfold atlas75FullFromStartupExplicit atlas75FullExplicit
 exact atlas75ExplicitFromG_congr (atlasGammaFromStartup490_eq x T L) _ _ _
theorem atlas75FullFromStartupExplicit_eval {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):MvPolynomial.eval v∘atlas75FullFromStartupExplicit φ U I W hu hi hw hw' x T L basis i=atlas75FullActual φ U I W hu hi hw hw' x T L basis i v:=by
 rw [atlas75FullFromStartupExplicit_eq]
 exact atlas75FullExplicit_eval φ U I W hu hi hw hw' x T L basis i v
theorem atlas75FullFromStartupExplicit_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75):cube (atlas75FullFromStartupExplicit φ U I W hu hi hw hw' x T L basis i)=0:=by
 rw [atlas75FullFromStartupExplicit_eq]
 exact atlas75FullExplicit_valid φ U I W hu hi hw hw' x T L basis i
#print axioms atlasGammaFromStartup490_eq
#print axioms atlas75FullFromStartupExplicit_eq
#print axioms atlas75FullFromStartupExplicit_eval
#print axioms atlas75FullFromStartupExplicit_valid
end
end AtlasD6SourceMultiCRT

