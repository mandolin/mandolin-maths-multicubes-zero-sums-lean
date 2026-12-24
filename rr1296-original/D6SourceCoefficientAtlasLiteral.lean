import D6SourceCoefficientGamma364
import D6SourceAtlasLiteralCorrected
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6ActualIntegerAllInputs AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst AtlasD6PolyEmbed364 AtlasD6FourMap D6ActualAtlasJoin
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def quadMap {A B:Type}(f:A→B)(x:Quad A):Quad B:=⟨f x.n,f x.h,f x.s,f x.z,f x.q⟩
def tupleQuad {A:Type}(x:A×A×A×A×A):Quad A:=⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩
theorem quadMap_joint (f:LocalPI→+*ℤ)(x y:Quad LocalPI):quadMap f (joint x y)=joint (quadMap f x) (quadMap f y):=by
 cases x;cases y
 simp only [joint,quadMap,map_add,map_sub,map_mul,map_pow,map_ofNat]
theorem quadMap_neutral (f:LocalPI→+*ℤ):quadMap f (neutral:Quad LocalPI)=(neutral:Quad ℤ):=by simp [quadMap,neutral]
def selectorP (j:Nat):LocalPI:=∏ h:Fin 11,if j.testBit h.val then MvPolynomial.X ⟨327+h.val,by omega⟩ else 1-MvPolynomial.X ⟨327+h.val,by omega⟩
def spliceP (e:LocalPI)(i:Fin 364):LocalPI:=
 if 327 ≤ i.val ∧ i.val < 360 then (if i.val=359 then 1 else 0)
 else MvPolynomial.C (atlasBase i)+(MvPolynomial.X i-MvPolynomial.C (atlasBase i))*e
theorem selectorP_eval (v:Fin 364→ℤ)(j:Nat):MvPolynomial.eval v (selectorP j)=atlasSelector v j:=by
 unfold selectorP atlasSelector
 rw [map_prod]
 apply Finset.prod_congr rfl
 intro h _
 split_ifs <;> simp
theorem spliceP_eval (v:Fin 364→ℤ)(e:LocalPI):MvPolynomial.eval v∘spliceP e=D6AtlasNeutralActual.splice atlasBase v (MvPolynomial.eval v e):=by
 funext i
 simp only [Function.comp_apply,spliceP,D6AtlasNeutralActual.splice]
 split_ifs <;> simp
def spliceSubst (e:LocalPI):LocalPI→+*LocalPI:=MvPolynomial.eval₂Hom MvPolynomial.C (spliceP e)
theorem spliceSubst_eval (v:Fin 364→ℤ)(e:LocalPI):
 (MvPolynomial.eval v).comp (spliceSubst e)=MvPolynomial.eval (D6AtlasNeutralActual.splice atlasBase v (MvPolynomial.eval v e)):=by
 ext j
 · simp [spliceSubst]
 · simpa [spliceSubst] using congrFun (spliceP_eval v e) j
attribute [local irreducible] actualGamma364_v2
theorem tupleQuad_int_eq (u:ℤ×ℤ×ℤ×ℤ×ℤ):tupleQuad u=D6AtlasNeutralActual.toQuad u:=rfl
theorem atlasLeaf_model_family
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout):
 ∃P:Nat→Quad LocalPI,∀v:Fin 364→ℤ,∀j,
 quadMap (MvPolynomial.eval v) (P j)=atlasLeaf_v2 x T L v j (atlasSelector v j):=by
 choose O hO using (fun i:Fin 1296=>gamma364_actual_coeff_model (i.val==0) (x i) (T i) (L i))
 let P:=fun j:Nat=>if h:j<1296 then tupleQuad (tupleMap (spliceSubst (selectorP j)) (O ⟨j,h⟩)) else (neutral:Quad LocalPI)
 refine ⟨P,?_⟩
 intro v j
 unfold P atlasLeaf_v2
 split_ifs with h
 · change tupleQuad (tupleMap ((MvPolynomial.eval v).comp (spliceSubst (selectorP j))) (O ⟨j,h⟩))=_
   have hh:(MvPolynomial.eval v).comp (spliceSubst (selectorP j))=MvPolynomial.eval (D6AtlasNeutralActual.splice atlasBase v (atlasSelector v j)):=by
     rw [←selectorP_eval]
     exact spliceSubst_eval v (selectorP j)
   rw [hh,hO ⟨j,h⟩]
   exact tupleQuad_int_eq _
 · exact quadMap_neutral _
theorem quadFold_eval (v:Fin 364→ℤ)(P:Nat→Quad LocalPI)(Q:Nat→Quad ℤ)(h:∀j,quadMap (MvPolynomial.eval v) (P j)=Q j)
 (a:Quad LocalPI)(tags:List Nat):
 quadMap (MvPolynomial.eval v) (tags.foldl (fun r j=>joint r (P j)) a)=tags.foldl (fun r j=>joint r (Q j)) (quadMap (MvPolynomial.eval v) a):=by
 induction tags generalizing a with
 | nil=>rfl
 | cons j js ih=>simp only [List.foldl_cons];rw [ih,quadMap_joint,h]
theorem atlasLiteral_actual_coeff_model
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout):
 ∃A:Quad LocalPI,∀v:Fin 364→ℤ,quadMap (MvPolynomial.eval v) A=atlasLiteral_v2 x T L v:=by
 obtain ⟨P,hP⟩:=atlasLeaf_model_family x T L
 refine ⟨(List.range 1296).foldl (fun r j=>joint r (P j)) (neutral:Quad LocalPI),?_⟩
 intro v
 rw [quadFold_eval v P (fun j=>atlasLeaf_v2 x T L v j (atlasSelector v j)) (hP v),quadMap_neutral]
 rfl
#print axioms atlasLeaf_model_family
#print axioms atlasLiteral_actual_coeff_model
end
end AtlasD6SourceMultiCRT


