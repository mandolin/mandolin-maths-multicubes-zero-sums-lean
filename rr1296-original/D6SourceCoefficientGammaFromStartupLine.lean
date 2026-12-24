import D6SourceCoefficientPaddedStartupLine
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open MvPolynomial AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6CoefficientActual AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6ActualNeutral AtlasD6Tag1Ungarded AtlasD6SourceUniversal
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
theorem intMultiEval_reflect {m:Nat}(r:MultiRaw m→ℤ):
 ScalarReflect (MvPolynomial.eval r:MultiPI m→+*ℤ):=by
 refine ⟨(MvPolynomial.C:ℤ→+*MultiPI m).range,?_⟩
 intro p hp h
 obtain ⟨z,rfl⟩:=hp
 simpa using h
theorem intMultiEval_rename {m:Nat}(r:MultiRaw m→ℤ)(i:Fin m):
 (MvPolynomial.eval r).comp (localRawRenameI i)=MvPolynomial.eval (localRawRead r i):=by
 ext j
 · simp [localRawRenameI]
 · simp [localRawRenameI,localRawRead]
def gammaFromStartupLine (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ)(e:ℤ):ℤ×ℤ×ℤ×ℤ×ℤ:=
 let r:=gamma364Raw zero (D6AtlasNeutralActual.splice atlasBase v e)
 mixedOutFromStarts (fun _:Fin 1=>mapStart (Polynomial.evalRingHom e) (actualStartupLine zero v)) (fun j=>r (Sum.inr j))
 (fun _=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>1)
attribute [local irreducible] mixedOutFromStarts mixedOutActualZ explicitStart22 actualStartupLine mixedCoeffFromStartup actualGamma364_v2
theorem gammaFromStartupLine_eval (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ)(e:ℤ):
 gammaFromStartupLine zero x T L v e=actualGamma364_v2 zero x T L (D6AtlasNeutralActual.splice atlasBase v e):=by
 let r:=gamma364Raw zero (D6AtlasNeutralActual.splice atlasBase v e)
 have h:=mixedCoeff_eval_actual (fun _:Fin 1=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>1)
   (mixedCoeffFromStartup (fun _:Fin 1=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>1))
   (mixedCoeffFromStartup_exact _ _ _ _ _ _ _) r
 unfold mixedCoeffFromStartup at h
 rw [mixedOutFromStarts_map _ (intMultiEval_reflect r)] at h
 have hs:mapStart (MvPolynomial.eval r)∘(fun i:Fin 1=>mapStart (localRawRenameI i) explicitStart22)=
    (fun _:Fin 1=>mapStart (Polynomial.evalRingHom e) (actualStartupLine zero v)):=by
   funext i
   have hi:i=0:=Subsingleton.elim _ _
   subst i
   rw [Function.comp_apply,mapStart_comp',intMultiEval_rename]
   exact (actualStartupLine_eval zero v e).symm
 have hr:(MvPolynomial.eval r)∘(fun j:Fin 101=>MvPolynomial.X (Sum.inr j):Fin 101→MultiPI 1)=(fun j=>r (Sum.inr j)):=by funext j;simp
 rw [hs,hr] at h
 unfold gammaFromStartupLine actualGamma364_v2
 exact h
#print axioms intMultiEval_reflect
#print axioms intMultiEval_rename
#print axioms gammaFromStartupLine_eval
end
end AtlasD6SourceMultiCRT




