import D6SourceCoefficientExplicitStartup22
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasD6GenericStart AtlasD6PolyQ AtlasD6ActualLowerSession AtlasRaw137 AtlasEmbed AtlasIntegralBasis
noncomputable section
def universalEExplicit (n:Nat):AtlasD6CoefficientSpectrum.R:=
 ratIntExtract ((AtlasD6CoefficientSpectrum.pairP n).1+AtlasD6CoefficientSpectrum.castP AtlasD6CoefficientSpectrum.rI*(AtlasD6CoefficientSpectrum.pairP n).2)
def universalEpExplicit (n:Nat):AtlasD6CoefficientSpectrum.R:=
 ratIntExtract (AtlasD6CoefficientSpectrum.pairP n).2
theorem universalEExplicit_cast (n:Nat):AtlasD6CoefficientSpectrum.castP (universalEExplicit n)=
 (AtlasD6CoefficientSpectrum.pairP n).1+AtlasD6CoefficientSpectrum.castP AtlasD6CoefficientSpectrum.rI*(AtlasD6CoefficientSpectrum.pairP n).2:=ratIntExtract_exact _ (AtlasD6CoefficientSpectrum.pairP_e_lift_all n)
theorem universalEpExplicit_cast (n:Nat):AtlasD6CoefficientSpectrum.castP (universalEpExplicit n)=(AtlasD6CoefficientSpectrum.pairP n).2:=ratIntExtract_exact _ (AtlasD6CoefficientSpectrum.pairP_ep_lift_all n)
def iEArrayExplicit (j:Fin 82):LocalPI:=substI (universalEExplicit j.val)
def iEpArrayExplicit (j:Fin 82):LocalPI:=substI (universalEpExplicit j.val)
theorem iEArrayExplicit_cast (j:Fin 82):localCoeffCast (iEArrayExplicit j)=liftP (pE vars pR j):=by
 unfold iEArrayExplicit
 have h:=congrArg (fun f:AtlasD6CoefficientSpectrum.R→+*PP=>f (universalEExplicit j.val)) subst_map_comm
 change localCoeffCast (substI (universalEExplicit j.val))=substP (AtlasD6CoefficientSpectrum.castP (universalEExplicit j.val)) at h
 rw [h,universalEExplicit_cast,map_add,map_mul,subst_r]
 apply coeff_eq_of_eval
 intro v
 rw [map_add,map_mul,liftP_eval,pE,liftP_eval,map_add,map_mul]
 have h1:=congrArg Prod.fst (spectral_eval_pair v j.val)
 have h2:=congrArg Prod.snd (spectral_eval_pair v j.val)
 exact congrArg₂ (fun a b=>a+readEval (embed (v137 v)) pR*b) h1 h2
theorem iEpArrayExplicit_cast (j:Fin 82):localCoeffCast (iEpArrayExplicit j)=liftP (pEp vars pR j):=by
 unfold iEpArrayExplicit
 have h:=congrArg (fun f:AtlasD6CoefficientSpectrum.R→+*PP=>f (universalEpExplicit j.val)) subst_map_comm
 change localCoeffCast (substI (universalEpExplicit j.val))=substP (AtlasD6CoefficientSpectrum.castP (universalEpExplicit j.val)) at h
 rw [h,universalEpExplicit_cast]
 apply coeff_eq_of_eval
 intro v
 rw [pEp,liftP_eval]
 exact congrArg Prod.snd (spectral_eval_pair v j.val)
theorem localCoeffCast_inj:Function.Injective localCoeffCast:=MvPolynomial.map_injective _ Int.cast_injective
theorem iEArrayExplicit_eq (j:Fin 82):iEArrayExplicit j=iEArray j:=by
 apply localCoeffCast_inj
 rw [iEArrayExplicit_cast,coeff_iEArray]
theorem iEpArrayExplicit_eq (j:Fin 82):iEpArrayExplicit j=iEpArray j:=by
 apply localCoeffCast_inj
 rw [iEpArrayExplicit_cast]
 exact (Classical.choose_spec (coeff_pEp j)).symm
#print axioms universalEExplicit_cast
#print axioms universalEpExplicit_cast
#print axioms iEArrayExplicit_eq
#print axioms iEpArrayExplicit_eq
end
end AtlasD6CoefficientActual
