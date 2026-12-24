import D6SourceCoefficientAtlasLiteralValid
import D6SourceSevenAtlas75Unified
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6ActualIntegerAllInputs AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst AtlasD6PolyEmbed364 AtlasD6FourMap D6ActualAtlasJoin AtlasD6SevenActual
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
abbrev AtlasPI490:=MvPolynomial (Fin 490) ℤ
def packCoeff (i:Fin 513):AtlasPI490:=
 if h:i.val<338 then MvPolynomial.X ⟨i.val,by omega⟩
 else if i.val<360 then 0
 else if h2:i.val<512 then MvPolynomial.X ⟨i.val-22,by omega⟩ else 1
theorem packCoeff_eval (v:Fin 490→ℤ)(i:Fin 513):
 MvPolynomial.eval v (packCoeff i)=atlas75Pack v i:=by
 unfold packCoeff atlas75Pack
 split_ifs <;> simp
def gammaCoeffAssign (j:Fin 364):AtlasPI490:=packCoeff ⟨j.val,by omega⟩
def tailCoeffAssign (j:Fin 149):AtlasPI490:=packCoeff ⟨364+j.val,by omega⟩
theorem gammaCoeffAssign_eval (v:Fin 490→ℤ)(j:Fin 364):
 MvPolynomial.eval v (gammaCoeffAssign j)=atlas75Gamma v j:=packCoeff_eval v _
theorem tailCoeffAssign_eval (v:Fin 490→ℤ)(j:Fin 149):
 MvPolynomial.eval v (tailCoeffAssign j)=atlas75Tail v j:=packCoeff_eval v _
theorem tailCoeffAssign_scale:tailCoeffAssign 148=1:=by
 simp [tailCoeffAssign,packCoeff]
def gammaPackSubst:LocalPI→+*AtlasPI490:=MvPolynomial.eval₂Hom MvPolynomial.C gammaCoeffAssign
theorem gammaPackSubst_eval (v:Fin 490→ℤ):
 (MvPolynomial.eval v).comp gammaPackSubst=MvPolynomial.eval (atlas75Gamma v):=by
 ext j
 · simp [gammaPackSubst]
 · simpa [gammaPackSubst] using gammaCoeffAssign_eval v j
theorem packMap_err (A:Quad LocalPI):err (quadMap gammaPackSubst A)=gammaPackSubst (err A):=by
 cases A
 simp only [err,quadMap,map_add,map_sub,map_pow,map_mul,map_ofNat]
theorem quadMap_pack_eval (v:Fin 490→ℤ)(A:Quad LocalPI):
 quadMap (MvPolynomial.eval v) (quadMap gammaPackSubst A)=quadMap (MvPolynomial.eval (atlas75Gamma v)) A:=by
 cases A
 unfold quadMap
 congr 1 <;> exact congrArg (fun f:LocalPI→+*ℤ=>f _) (gammaPackSubst_eval v)
theorem atlas75Gamma_coeff_model_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k)):
 ∃G:Quad AtlasPI490,err G=0 ∧ ∀v:Fin 490→ℤ,quadMap (MvPolynomial.eval v) G=atlasLiteral_v2 x T L (atlas75Gamma v):=by
 obtain ⟨A,hA,hEval⟩:=atlasLiteral_coeff_model_valid φ U I W hu hi hw hw' x T L basis
 refine ⟨quadMap gammaPackSubst A,?_,?_⟩
 · rw [packMap_err,hA,map_zero]
 · intro v
   rw [quadMap_pack_eval,hEval]
#print axioms atlas75Gamma_coeff_model_valid
#print axioms packCoeff_eval
#print axioms tailCoeffAssign_scale
end
end AtlasD6SourceMultiCRT
