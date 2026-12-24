import D6SourceCoefficientPhysicalFastAtlas75
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6ActualNeutral AtlasD6Tag1Ungarded AtlasD6SourceUniversal
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def fastPhysicalGamma364 (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):ℤ×ℤ×ℤ×ℤ×ℤ:=
 let r:=gamma364Raw zero v
 gammaWithScalarStartupRaw (fastScalarPrefixCore (v137 (localRawRead r 0))) zero x T L v
attribute [local irreducible] mixedOutFromStarts mixedOutActualZ explicitStart22 mixedCoeffFromStartup actualGamma364_v2 fastScalarPrefixCore
theorem fastPhysicalGamma364_eq (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):
 fastPhysicalGamma364 zero x T L v=actualGamma364_v2 zero x T L v:=by
 let r:=gamma364Raw zero v
 have h:=mixedCoeff_eval_actual (fun _:Fin 1=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>1)
   (mixedCoeffFromStartup (fun _:Fin 1=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>1))
   (mixedCoeffFromStartup_exact _ _ _ _ _ _ _) r
 unfold mixedCoeffFromStartup at h
 rw [mixedOutFromStarts_map _ (intMultiEval_reflect r)] at h
 have hs:mapStart (MvPolynomial.eval r)∘(fun i:Fin 1=>mapStart (localRawRenameI i) explicitStart22)=
    (fun _:Fin 1=>scalarStartI (localRawRead r 0)):=by
   funext i
   have hi:i=0:=Subsingleton.elim _ _
   subst i
   rw [Function.comp_apply,mapStart_comp',intMultiEval_rename]
   rfl
 have hr:(MvPolynomial.eval r)∘(fun j:Fin 101=>MvPolynomial.X (Sum.inr j):Fin 101→MultiPI 1)=(fun j=>r (Sum.inr j)):=by funext j;simp
 rw [hs,hr] at h
 unfold fastPhysicalGamma364 gammaWithScalarStartupRaw actualGamma364_v2
 dsimp only
 rw [fastScalarPrefixCore_eq,scalarPrefixCore_exact]
 exact h
#print axioms fastPhysicalGamma364_eq
end
end AtlasD6SourceMultiCRT
