import D6SourceCoefficientExplicitAtlasFromStartup
import D6SourceCoefficientBankedAtlas75
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel
noncomputable section
def selectorLine (v:Fin 364→ℤ)(i:Fin 364):Polynomial ℤ:=
 if fixedSplicePort i then Polynomial.C (if i.val=359 then 1 else 0)
 else Polynomial.C (atlasBase i)+Polynomial.C (v i-atlasBase i)*Polynomial.X
def lineSubst (v:Fin 364→ℤ):LocalPI→+*Polynomial ℤ:=
 MvPolynomial.eval₂Hom Polynomial.C (selectorLine v)
theorem selectorLine_eval (v:Fin 364→ℤ)(e:ℤ):
 (Polynomial.evalRingHom e)∘selectorLine v=D6AtlasNeutralActual.splice atlasBase v e:=by
 funext i
 simp only [Function.comp_apply,selectorLine,fixedSplicePort,D6AtlasNeutralActual.splice]
 by_cases h:327 ≤ i.val ∧ i.val < 360 <;> simp [h]
theorem lineSubst_eval (v:Fin 364→ℤ)(e:ℤ):
 (Polynomial.evalRingHom e).comp (lineSubst v)=MvPolynomial.eval (D6AtlasNeutralActual.splice atlasBase v e):=by
 ext j
 · simp [lineSubst]
 · simpa [lineSubst] using congrFun (selectorLine_eval v e) j
theorem lineSubst_eval_poly (v:Fin 364→ℤ)(e:ℤ)(p:LocalPI):
 Polynomial.eval e (lineSubst v p)=MvPolynomial.eval (D6AtlasNeutralActual.splice atlasBase v e) p:=
 DFunLike.congr_fun (lineSubst_eval v e) p
def startupLine (v:Fin 364→ℤ):Start (Polynomial ℤ):=
 mapStart (lineSubst v) explicitStart22
theorem startupLine_eval (v:Fin 364→ℤ)(e:ℤ):
 mapStart (Polynomial.evalRingHom e) (startupLine v)=
 mapStart (MvPolynomial.eval (D6AtlasNeutralActual.splice atlasBase v e)) explicitStart22:=by
 rw [startupLine,mapStart_comp',lineSubst_eval]
#print axioms selectorLine_eval
#print axioms lineSubst_eval
#print axioms lineSubst_eval_poly
#print axioms startupLine_eval
end
end AtlasD6SourceMultiCRT


