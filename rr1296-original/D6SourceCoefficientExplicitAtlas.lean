import D6SourceCoefficientExplicitGamma
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6ActualIntegerAllInputs AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst AtlasD6PolyEmbed364 AtlasD6FourMap D6ActualAtlasJoin AtlasD6SevenActual
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def atlasLeafExplicit (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(j:Nat):Quad LocalPI:=
 if h:j<1296 then
   let i:Fin 1296:=⟨j,h⟩
   tupleQuad (tupleMap (spliceSubst (selectorP j)) (gamma364CoeffExplicit (j==0) (x i) (T i) (L i)))
 else neutral
attribute [local irreducible] actualGamma364_v2 gamma364CoeffExplicit
theorem atlasLeafExplicit_eval (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ)(j:Nat):
 quadMap (MvPolynomial.eval v) (atlasLeafExplicit x T L j)=atlasLeaf_v2 x T L v j (atlasSelector v j):=by
 unfold atlasLeafExplicit atlasLeaf_v2
 split_ifs with h
 · change tupleQuad (tupleMap ((MvPolynomial.eval v).comp (spliceSubst (selectorP j))) (gamma364CoeffExplicit (j==0) (x ⟨j,h⟩) (T ⟨j,h⟩) (L ⟨j,h⟩)))=_
   have hh:(MvPolynomial.eval v).comp (spliceSubst (selectorP j))=MvPolynomial.eval (D6AtlasNeutralActual.splice atlasBase v (atlasSelector v j)):=by
     rw [←selectorP_eval]
     exact spliceSubst_eval v (selectorP j)
   rw [hh,gamma364CoeffExplicit_eval]
   exact tupleQuad_int_eq _
 · exact quadMap_neutral _
def atlasLiteralExplicit (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout):Quad LocalPI:=
 (List.range 1296).foldl (fun r j=>joint r (atlasLeafExplicit x T L j)) neutral
theorem atlasLiteralExplicit_eval (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):
 quadMap (MvPolynomial.eval v) (atlasLiteralExplicit x T L)=atlasLiteral_v2 x T L v:=by
 unfold atlasLiteralExplicit
 rw [quadFold_eval v _ (fun j=>atlasLeaf_v2 x T L v j (atlasSelector v j)) (atlasLeafExplicit_eval x T L v),quadMap_neutral]
 rfl
attribute [local irreducible] atlasLiteralExplicit atlasLiteral_v2
theorem atlasLiteralExplicit_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k)):
 err (atlasLiteralExplicit x T L)=0:=by
 apply (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
 change localCoeffCast (err (atlasLiteralExplicit x T L))=localCoeffCast 0
 apply coeff_eq_of_eval
 intro v
 rw [ev_cast_local,ev_cast_local,quadMap_err,atlasLiteralExplicit_eval,atlasLiteral_v2_valid φ U I W hu hi hw hw' x T L basis,map_zero]
def atlasGammaExplicit490 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout):Quad AtlasPI490:=
 quadMap gammaPackSubst (atlasLiteralExplicit x T L)
theorem atlasGammaExplicit490_eval (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 490→ℤ):
 quadMap (MvPolynomial.eval v) (atlasGammaExplicit490 x T L)=atlasLiteral_v2 x T L (atlas75Gamma v):=by
 unfold atlasGammaExplicit490
 rw [quadMap_pack_eval,atlasLiteralExplicit_eval]
theorem atlasGammaExplicit490_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k)):
 err (atlasGammaExplicit490 x T L)=0:=by
 unfold atlasGammaExplicit490
 rw [packMap_err,atlasLiteralExplicit_valid φ U I W hu hi hw hw' x T L basis,map_zero]
#print axioms atlasLeafExplicit_eval
#print axioms atlasLiteralExplicit_eval
#print axioms atlasGammaExplicit490_eval
#print axioms atlasGammaExplicit490_valid
end
end AtlasD6SourceMultiCRT

