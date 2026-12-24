import D6SourceCoefficientAtlasLiteral
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6ActualIntegerAllInputs AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst AtlasD6PolyEmbed364 AtlasD6FourMap D6ActualAtlasJoin
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
theorem quadMap_err (f:LocalPI→+*ℤ)(x:Quad LocalPI):f (err x)=err (quadMap f x):=by
 cases x
 simp only [err,quadMap,map_add,map_sub,map_pow,map_mul,map_ofNat]
theorem atlasLiteral_coeff_model_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k)):
 ∃A:Quad LocalPI,err A=0 ∧ ∀v:Fin 364→ℤ,quadMap (MvPolynomial.eval v) A=atlasLiteral_v2 x T L v:=by
 obtain ⟨A,hA⟩:=atlasLiteral_actual_coeff_model x T L
 refine ⟨A,?_,hA⟩
 apply (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
 change localCoeffCast (err A)=localCoeffCast 0
 apply coeff_eq_of_eval
 intro v
 rw [ev_cast_local,ev_cast_local,quadMap_err,hA,atlasLiteral_v2_valid φ U I W hu hi hw hw' x T L basis,map_zero]
#print axioms atlasLiteral_coeff_model_valid
end
end AtlasD6SourceMultiCRT
