import D6SourceCoefficientStartupLine
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6ActualLowerSession AtlasD6ActualNeutral
noncomputable section
def paddedSelectorLine (zero:Bool)(v:Fin 364→ℤ)(i:Fin 364):Polynomial ℤ:=
 if i.val < 263 ∧ (zero=false ∨ i.val < 137 ∨ 143 ≤ i.val)
 then selectorLine v i else Polynomial.C (neutral i)
def paddedLineSubst (zero:Bool)(v:Fin 364→ℤ):LocalPI→+*Polynomial ℤ:=
 MvPolynomial.eval₂Hom Polynomial.C (paddedSelectorLine zero v)
theorem paddedSelectorLine_eval (zero:Bool)(v:Fin 364→ℤ)(e:ℤ):
 Polynomial.evalRingHom e∘paddedSelectorLine zero v=
 localRawRead (gamma364Raw zero (D6AtlasNeutralActual.splice atlasBase v e)) 0:=by
 funext i
 simp only [Function.comp_apply,paddedSelectorLine,localRawRead,gamma364Raw,Sum.elim_inl]
 split_ifs with h
 · exact congrFun (selectorLine_eval v e) i
 · simp
theorem paddedLineSubst_eval (zero:Bool)(v:Fin 364→ℤ)(e:ℤ):
 (Polynomial.evalRingHom e).comp (paddedLineSubst zero v)=
 MvPolynomial.eval (localRawRead (gamma364Raw zero (D6AtlasNeutralActual.splice atlasBase v e)) 0):=by
 ext i
 · simp [paddedLineSubst]
 · simpa [paddedLineSubst] using congrFun (paddedSelectorLine_eval zero v e) i
def actualStartupLine (zero:Bool)(v:Fin 364→ℤ):Start (Polynomial ℤ):=
 mapStart (paddedLineSubst zero v) explicitStart22
theorem actualStartupLine_eval (zero:Bool)(v:Fin 364→ℤ)(e:ℤ):
 mapStart (Polynomial.evalRingHom e) (actualStartupLine zero v)=
 mapStart (MvPolynomial.eval (localRawRead (gamma364Raw zero (D6AtlasNeutralActual.splice atlasBase v e)) 0)) explicitStart22:=by
 rw [actualStartupLine,mapStart_comp',paddedLineSubst_eval]
#print axioms paddedSelectorLine_eval
#print axioms paddedLineSubst_eval
#print axioms actualStartupLine_eval
end
end AtlasD6SourceMultiCRT



