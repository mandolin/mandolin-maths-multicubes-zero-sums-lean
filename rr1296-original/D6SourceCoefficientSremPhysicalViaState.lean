import D6SourceCoefficientSremActualSparseBank
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open D6RationalStartupAST AtlasD6ActualLowerSession AtlasD6UniversalStart D6ActualAtlasJoin AtlasD6Tag1Ungarded AtlasD6SourceCell AtlasD6SourceLabel AtlasD6SevenActual
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
abbrev ScalarStateEval:=(AtlasD6GenericStart.P→+*ℚ)→LowerState ℚ
def adaptiveState : ScalarStateEval:=fastLowerStateAdaptiveSparse
def reciprocalState : ScalarStateEval:=fastLowerStateReciprocal
theorem adaptiveState_eq (f:AtlasD6GenericStart.P→+*ℚ):adaptiveState f=fastLowerStateDP f:=fastLowerStateAdaptiveSparse_eq f
theorem reciprocalState_eq (f:AtlasD6GenericStart.P→+*ℚ):reciprocalState f=fastLowerStateDP f:=fastLowerStateReciprocal_eq f
def prefixCoreViaState (F:ScalarStateEval)(u:Fin 137→ℤ):Start ℤ:=
 let v:=padPrefix u
 let f:=source137Scalar v
 extractScalarStart (startupFromScalars v (startupScalarsFromState f (F f)))
attribute [local irreducible] startupScalarsFromState extractScalarStart startupFromScalars
theorem prefixCoreViaState_eq (F:ScalarStateEval)(h:∀f,F f=fastLowerStateDP f)(u:Fin 137→ℤ):
 prefixCoreViaState F u=fastScalarPrefixCoreDP u:=by
 unfold prefixCoreViaState fastScalarPrefixCoreDP fastStartupScalarQDP fastStartupScalarsDP
 dsimp only
 rw [h]
def physicalGammaViaState (F:ScalarStateEval)(zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):ℤ×ℤ×ℤ×ℤ×ℤ:=
 let r:=gamma364Raw zero v
 gammaWithScalarStartupRaw (prefixCoreViaState F (v137 (localRawRead r 0))) zero x T L v
theorem physicalGammaViaState_eq (F:ScalarStateEval)(h:∀f,F f=fastLowerStateDP f)(zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):
 physicalGammaViaState F zero x T L v=actualGamma364_v2 zero x T L v:=by
 rw [←fastPhysicalGamma364DP_eq]
 unfold physicalGammaViaState fastPhysicalGamma364DP
 dsimp only
 rw [prefixCoreViaState_eq F h]
def cacheViaState (F:ScalarStateEval)(v:Fin 364→ℤ)(keys:List ℤ):List (ℤ×Start ℤ):=
 keys.map (fun k=>(k,prefixCoreViaState F (actualPrefix v k)))
theorem cacheViaState_eq (F:ScalarStateEval)(h:∀f,F f=fastLowerStateDP f)(v:Fin 364→ℤ)(keys:List ℤ):
 cacheViaState F v keys=fastScalarCacheEntriesDP v keys:=by
 unfold cacheViaState fastScalarCacheEntriesDP
 simp only [prefixCoreViaState_eq F h]
def atlasLiteralViaState (F:ScalarStateEval)(x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):Quad ℤ:=
 let s:=prefixBank v 11
 let d:=spliceDeltaBank v
 let cache:=cacheViaState F v (actualSelectorKeys v s)
 balancedFast ((List.range 1296).map fun j=>if hj:j<1296 then fastCachedBankedLeaf x T L v d s cache ⟨j,hj⟩ else neutral)
theorem atlasLiteralViaState_eq (F:ScalarStateEval)(h:∀f,F f=fastLowerStateDP f)(x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):
 atlasLiteralViaState F x T L v=atlasLiteral_v2 x T L v:=by
 rw [←fastCachedBankedLiteralDP_actual]
 unfold atlasLiteralViaState fastCachedBankedLiteralDP
 simp only [cacheViaState_eq F h]
theorem atlasLiteralViaState_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (F:ScalarStateEval)(h:∀f,F f=fastLowerStateDP f)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (v:Fin 364→ℤ):err (atlasLiteralViaState F x T L v)=0:=by
 rw [atlasLiteralViaState_eq F h]
 exact atlasLiteral_v2_valid φ U I W hu hi hw hw' x T L basis v
def atlas75ViaState {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (F:ScalarStateEval)(h:∀f,F f=fastLowerStateDP f)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):Fin 5→ℤ:=
 if hi':i.val<60 then
 atlas75Stage ⟨i.val,hi'⟩ (atlasLiteralViaState F x T L (atlas75Gamma v))
 (atlasLiteralViaState_valid φ U I W hu hi hw hw' F h x T L basis (atlas75Gamma v)) (atlas75Tail v)
 else atlas75Line ⟨i.val-60,by omega⟩ (v 0) (v 1)
theorem atlas75ViaState_eq {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (F:ScalarStateEval)(h:∀f,F f=fastLowerStateDP f)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):
 atlas75ViaState φ U I W hu hi hw hw' F h x T L basis i v=atlas75FullActual φ U I W hu hi hw hw' x T L basis i v:=by
 unfold atlas75ViaState atlas75FullActual atlas75FullFromGamma
 split_ifs
 · exact atlas75Stage_congr _ (atlasLiteralViaState_eq F h x T L (atlas75Gamma v)) _ _ _
 · rfl
theorem adaptivePhysicalGamma_eq (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):
 physicalGammaViaState adaptiveState zero x T L v=actualGamma364_v2 zero x T L v:=
 physicalGammaViaState_eq adaptiveState adaptiveState_eq zero x T L v
theorem reciprocalPhysicalGamma_eq (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):
 physicalGammaViaState reciprocalState zero x T L v=actualGamma364_v2 zero x T L v:=
 physicalGammaViaState_eq reciprocalState reciprocalState_eq zero x T L v
#print axioms adaptivePhysicalGamma_eq
#print axioms reciprocalPhysicalGamma_eq
#print axioms atlas75ViaState_eq
end
end AtlasD6SourceMultiCRT
