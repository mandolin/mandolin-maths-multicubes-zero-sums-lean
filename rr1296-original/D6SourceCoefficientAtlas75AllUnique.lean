import D6SourceCoefficientAtlas75Full
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6ActualIntegerAllInputs AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst AtlasD6PolyEmbed364 AtlasD6FourMap D6ActualAtlasJoin AtlasD6SevenActual
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
theorem eval490_cast_comm (v:Fin 490→ℤ):
 (MvPolynomial.eval (fun i=>(v i:ℚ))).comp (MvPolynomial.map (Int.castRingHom ℚ))=
 (Int.castRingHom ℚ).comp (MvPolynomial.eval v):=by
 ext j <;> simp
theorem int490_poly_grid_inj (p q:AtlasPI490)(h:∀v:Fin 490→ℤ,MvPolynomial.eval v p=MvPolynomial.eval v q):p=q:=by
 apply (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
 apply sub_eq_zero.mp
 apply AtlasD6DenseSpecialization.int_grid_zero
 intro v
 rw [map_sub]
 have hp:=congrArg (fun f:AtlasPI490→+*ℚ=>f p) (eval490_cast_comm v)
 have hq:=congrArg (fun f:AtlasPI490→+*ℚ=>f q) (eval490_cast_comm v)
 change MvPolynomial.eval (fun i=>(v i:ℚ)) (MvPolynomial.map (Int.castRingHom ℚ) p)=((MvPolynomial.eval v p:ℤ):ℚ) at hp
 change MvPolynomial.eval (fun i=>(v i:ℚ)) (MvPolynomial.map (Int.castRingHom ℚ) q)=((MvPolynomial.eval v q:ℤ):ℚ) at hq
 rw [hp,hq,h v,sub_self]
theorem atlas75All_coeff_models_unique {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k)):
 ∃!P:Fin 75→Fin 5→AtlasPI490,
 (∀i,cube (P i)=0) ∧
 (∀i v,MvPolynomial.eval v∘P i=atlas75FullActual φ U I W hu hi hw hw' x T L basis i v):=by
 choose P hP using (fun i:Fin 75=>atlas75FullActual_coeff_model φ U I W hu hi hw hw' x T L basis i)
 refine ⟨P,⟨fun i=>(hP i).1,fun i=>(hP i).2⟩,?_⟩
 intro Q hQ
 funext i j
 apply int490_poly_grid_inj
 intro v
 exact (congrFun (hQ.2 i v) j).trans (congrFun ((hP i).2 v) j).symm
#print axioms int490_poly_grid_inj
#print axioms atlas75All_coeff_models_unique
end
end AtlasD6SourceMultiCRT

