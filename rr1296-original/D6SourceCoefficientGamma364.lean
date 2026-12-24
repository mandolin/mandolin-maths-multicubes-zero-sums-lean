import D6SourceCoefficientMixedFull
import D6SourceAtlasGamma364Corrected
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6ActualIntOutput MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6ActualIntegerAllInputs AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst AtlasD6PolyEmbed364 AtlasD6FourMap AtlasD6ActualNeutral
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
theorem multiCast_eval {m:Nat}(v:MultiRaw m→ℤ):
 (multiEv v).comp coefficientCast=castQ.comp (MvPolynomial.eval v):=by
 ext j
 · simp [multiEv,coefficientCast,castQ]
 · simp [multiEv,coefficientCast,castQ]
theorem mixedCoeff_eval_actual {m:Nat}
 (z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (o:MultiPI m×MultiPI m×MultiPI m×MultiPI m×MultiPI m)
 (ho:tupleMap coefficientCast o=mixedOutSourceP z x T L negate sg wt)(v:MultiRaw m→ℤ):
 tupleMap (MvPolynomial.eval v) o=mixedOutActualZ z x T L negate sg wt v:=by
 have h:=mixedOutSource_eval z x T L negate sg wt v
 rw [←ho] at h
 change tupleMap ((multiEv v).comp coefficientCast) o=_ at h
 rw [multiCast_eval] at h
 change tupleMap castQ (tupleMap (MvPolynomial.eval v) o)=_ at h
 unfold mixedOutActualZ
 rw [←h]
 simp [tupleMap,castQ]
def gamma364CoeffAssign (zero:Bool):MultiRaw 1→LocalPI:=
 Sum.elim (fun p=>let j:=p.2; if j.val<263 ∧ (zero=false ∨ j.val<137 ∨ 143≤j.val) then MvPolynomial.X j else MvPolynomial.C (neutral j))
 (fun k=>MvPolynomial.X ⟨263+k.val,by have:=k.isLt;omega⟩)
def gamma364CoeffSubst (zero:Bool):MultiPI 1→+*LocalPI:=MvPolynomial.eval₂Hom MvPolynomial.C (gamma364CoeffAssign zero)
theorem gamma364CoeffAssign_eval (zero:Bool)(v:Fin 364→ℤ):
 MvPolynomial.eval v∘gamma364CoeffAssign zero=gamma364Raw zero v:=by
 funext j
 cases j with
 | inl a=>simp only [Function.comp_apply,gamma364CoeffAssign,gamma364Raw,Sum.elim_inl];split_ifs <;> simp
 | inr a=>simp [Function.comp_def,gamma364CoeffAssign,gamma364Raw]
theorem gamma364CoeffSubst_eval (zero:Bool)(v:Fin 364→ℤ):
 (MvPolynomial.eval v).comp (gamma364CoeffSubst zero)=MvPolynomial.eval (gamma364Raw zero v):=by
 ext j
 · simp [gamma364CoeffSubst]
 · simpa [gamma364CoeffSubst] using congrFun (gamma364CoeffAssign_eval zero v) j
theorem gamma364_actual_coeff_model (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout):
 ∃o:LocalPI×LocalPI×LocalPI×LocalPI×LocalPI,∀v:Fin 364→ℤ,
 tupleMap (MvPolynomial.eval v) o=actualGamma364_v2 zero x T L v:=by
 obtain ⟨O,hO⟩:=mixedSource_actual_integralCoeffs (fun _:Fin 1=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>1)
 refine ⟨tupleMap (gamma364CoeffSubst zero) O,?_⟩
 intro v
 change tupleMap ((MvPolynomial.eval v).comp (gamma364CoeffSubst zero)) O=_
 rw [gamma364CoeffSubst_eval]
 exact mixedCoeff_eval_actual _ _ _ _ _ _ _ O hO (gamma364Raw zero v)
#print axioms mixedCoeff_eval_actual
#print axioms gamma364_actual_coeff_model
end
end AtlasD6SourceMultiCRT

