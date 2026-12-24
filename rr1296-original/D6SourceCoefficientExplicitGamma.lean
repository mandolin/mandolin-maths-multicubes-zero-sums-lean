import D6SourceCoefficientFixedDivisor
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial
noncomputable section
variable {σ:Type*}[DecidableEq σ]
def ratIntExtract (p:MvPolynomial σ ℚ):MvPolynomial σ ℤ:=
 ∑ d∈p.support,monomial d (p.coeff d).num
theorem ratIntExtract_coeff (p:MvPolynomial σ ℚ)(m:σ→₀ℕ):
 (ratIntExtract p).coeff m=(p.coeff m).num:=by
 unfold ratIntExtract
 simp only [coeff_sum,coeff_monomial,Finset.sum_ite_eq']
 by_cases h:m∈p.support
 · simp [h]
 · have hm:p.coeff m=0:=notMem_support_iff.mp h
   simp [h,hm]
theorem ratIntExtract_cast (p:MvPolynomial σ ℤ):
 ratIntExtract (MvPolynomial.map (Int.castRingHom ℚ) p)=p:=by
 ext m
 rw [ratIntExtract_coeff,coeff_map]
 simp
theorem ratIntExtract_exact (p:MvPolynomial σ ℚ)
 (h:∃q:MvPolynomial σ ℤ,MvPolynomial.map (Int.castRingHom ℚ) q=p):
 MvPolynomial.map (Int.castRingHom ℚ) (ratIntExtract p)=p:=by
 obtain ⟨q,rfl⟩:=h
 rw [ratIntExtract_cast]
#print axioms ratIntExtract_coeff
#print axioms ratIntExtract_cast
#print axioms ratIntExtract_exact
end
end AtlasD6CoefficientActual
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6ActualIntegerAllInputs AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst AtlasD6PolyEmbed364 AtlasD6FourMap
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def mixedCoeffExplicit {m:Nat}(z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat):MultiPI m×MultiPI m×MultiPI m×MultiPI m×MultiPI m:=
 let a:=mixedOutSourceP z x T L negate sg wt
 (ratIntExtract a.1,ratIntExtract a.2.1,ratIntExtract a.2.2.1,ratIntExtract a.2.2.2.1,ratIntExtract a.2.2.2.2)
theorem mixedCoeffExplicit_exact {m:Nat}(z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat):
 tupleMap coefficientCast (mixedCoeffExplicit z x T L negate sg wt)=mixedOutSourceP z x T L negate sg wt:=by
 obtain ⟨a,ha⟩:=mixedSource_actual_integralCoeffs z x T L negate sg wt
 unfold mixedCoeffExplicit
 rw [←ha]
 simp only [tupleMap,coefficientCast,AtlasD6ActualIntOutput.castQ,ratIntExtract_cast]
def gamma364CoeffExplicit (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout):LocalPI×LocalPI×LocalPI×LocalPI×LocalPI:=
 tupleMap (gamma364CoeffSubst zero) (mixedCoeffExplicit (fun _:Fin 1=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>1))
theorem gamma364CoeffExplicit_eval (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):
 tupleMap (MvPolynomial.eval v) (gamma364CoeffExplicit zero x T L)=actualGamma364_v2 zero x T L v:=by
 unfold gamma364CoeffExplicit
 change tupleMap ((MvPolynomial.eval v).comp (gamma364CoeffSubst zero)) _=_
 rw [gamma364CoeffSubst_eval]
 exact mixedCoeff_eval_actual _ _ _ _ _ _ _ _ (mixedCoeffExplicit_exact _ _ _ _ _ _ _) (gamma364Raw zero v)
#print axioms mixedCoeffExplicit_exact
#print axioms gamma364CoeffExplicit_eval
end
end AtlasD6SourceMultiCRT

