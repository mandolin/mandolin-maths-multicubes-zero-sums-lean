import D6SourceMixedIntegerAllRaw
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6SourceRootRelabel AtlasD6ActualIntegerAllInputs AtlasD6ActualIntOutput AtlasD6UniversalStart AtlasD6SourceUniversal AtlasD6Tag1Ungarded AtlasD6GammaLinkFinal AtlasD6GammaTag1Late AtlasD6GammaRawFirst
open D6FormalActualPorts D6PhysicalActualELiteral GammaActualAllFixedNat
noncomputable section
variable {m:Nat}
abbrev MultiPI (m:Nat):=MvPolynomial (MultiRaw m) ℤ
def coefficientCast : MultiPI m→+*MultiPP m:=MvPolynomial.map castQ
theorem coefficientCast_injective : Function.Injective (coefficientCast (m:=m)):=MvPolynomial.map_injective _ Int.cast_injective
theorem localRenameReflect (i:Fin m):ScalarReflect (localRawRename i):=by
 apply reflect_injective
 exact MvPolynomial.rename_injective _ (fun a b h=>congrArg Prod.snd (Sum.inl.inj h))
theorem mixedFromRenamed_sourceP (z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat):
 mixedOutFromStarts (fun i=>mapStart (localRawRename i) labelStartP) (rawUpperP (m:=m)) z x T L negate sg wt=
 mixedOutSourceP z x T L negate sg wt:=by
 unfold mixedOutFromStarts mixedOutSourceP
 have hbank: (fun i=>mixedBank (mapStart (localRawRename i) labelStartP) (z i) (x i) (T i) (L i))=
  (fun i=>mixedLocalBankP (z i) (x i) (T i) (L i) i):=by
   funext i
   exact (mixedBank_map labelStartP (z i) (x i) (T i) (L i) (localRawRename i) (localRenameReflect i)).symm
 rw [hbank]
 have hq:(fun i:Fin m=>(mapStart (localRawRename i) labelStartP).q)=multiLocalQP:=rfl
 rw [hq]
 change actualMultiOut _ _ _ _=actualMultiOut _ _ _ _
 congr 3
 all_goals first | rfl |
   (funext i k; simp only [Function.comp_apply,mixedLocalDP,mixedLocalYP,mixedLocalEP];
    apply congrArg (portRelabel (localBankIn i));
    have h:=mixedLateD_map labelStartP (z i) (x i) (T i) (L i) (localRawRename i) (localRenameReflect i) (mixedBank labelStartP (z i) (x i) (T i) (L i)) negate;
    rw [show localRawRename i∘mixedBank labelStartP (z i) (x i) (T i) (L i)=mixedLocalBankP (z i) (x i) (T i) (L i) i from rfl] at h;
    exact (congrFun h k).symm) |
   (funext i k; simp only [Function.comp_apply,mixedLocalDP,mixedLocalYP,mixedLocalEP];
    apply congrArg (portRelabel (localBankIn i));
    have h:=mixedLateY_map labelStartP (z i) (x i) (T i) (L i) (localRawRename i) (localRenameReflect i) (mixedBank labelStartP (z i) (x i) (T i) (L i)) negate;
    exact (congrFun h k).symm) |
   (funext i k; simp only [Function.comp_apply,mixedLocalDP,mixedLocalYP,mixedLocalEP];
    apply congrArg (portRelabel (localBankIn i));
    have h:=mixedLateE_map labelStartP (z i) (x i) (T i) (L i) (localRawRename i) (localRenameReflect i) (mixedBank labelStartP (z i) (x i) (T i) (L i)) negate;
    exact (congrFun h k).symm)
theorem mixedCoefficientLift_from_start (s:Fin m→Start (MultiPI m))
 (hs:∀i,mapStart coefficientCast (s i)=mapStart (localRawRename i) labelStartP)
 (z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat):
 ∃o:MultiPI m×MultiPI m×MultiPI m×MultiPI m×MultiPI m,
 tupleMap coefficientCast o=mixedOutSourceP z x T L negate sg wt:=by
 let r:Fin (57+44*m)→MultiPI m:=fun i=>MvPolynomial.X (Sum.inr i)
 refine ⟨mixedOutFromStarts s r z x T L negate sg wt,?_⟩
 rw [mixedOutFromStarts_map coefficientCast (reflect_injective _ coefficientCast_injective)]
 have hstart:mapStart coefficientCast∘s=(fun i=>mapStart (localRawRename i) labelStartP):=funext hs
 have hr:coefficientCast∘r=rawUpperP (m:=m):=by funext i;simp [r,coefficientCast,rawUpperP]
 rw [hstart,hr,mixedFromRenamed_sourceP]
#print axioms coefficientCast_injective
#print axioms localRenameReflect
#print axioms mixedFromRenamed_sourceP
#print axioms mixedCoefficientLift_from_start
end
end AtlasD6SourceMultiCRT
