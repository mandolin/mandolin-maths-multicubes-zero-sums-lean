import D6SourceCoefficientPhysicalLowerTapesDP
import D6SourceCoefficientPhysicalFastGamma364
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6GenericStart
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def fastLowerStateDP (f:P→+*B):LowerState B:=
 let e:=fastOutputs f
 let z:=AtlasSix.mkZ (aAST f) (tauAST f) (e[1]).1
 let c:=fastC f e
 let tape:=lowerTapesFromBanksDP f e (fastScalarPower f e) (fastPower f) (freezeFn (fun j=>momentBankFn (rAST f) (fAST f j)))
 lowerStateFromTapes f tape z c
theorem fastLowerStateDP_eq (f:P→+*B):fastLowerStateDP f=fastLowerState f:=by
 unfold fastLowerStateDP fastLowerState
 dsimp only
 rw [freezeFn_eq,lowerTapesFromBanksDP_eq]
def fastStartupScalarsDP (f:P→+*B):StartupScalars B:=
 startupScalarsFromState f (fastLowerStateDP f)
theorem fastStartupScalarsDP_eq (f:P→+*B):fastStartupScalarsDP f=fastStartupScalars f:=by
 unfold fastStartupScalarsDP fastStartupScalars
 rw [fastLowerStateDP_eq]
#print axioms fastLowerStateDP_eq
end
end D6RationalStartupAST
namespace AtlasD6SourceMultiCRT
open D6RationalStartupAST AtlasD6ActualLowerSession AtlasD6UniversalStart D6ActualAtlasJoin AtlasD6Tag1Ungarded AtlasD6SourceCell AtlasD6SourceLabel AtlasD6SevenActual
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def fastStartupScalarQDP (v:Fin 364→ℤ):Start ℚ:=
 startupFromScalars v (fastStartupScalarsDP (source137Scalar v))
theorem fastStartupScalarQDP_eq (v:Fin 364→ℤ):fastStartupScalarQDP v=fastStartupScalarQ v:=by
 unfold fastStartupScalarQDP fastStartupScalarQ
 rw [fastStartupScalarsDP_eq]
def fastScalarPrefixCoreDP (u:Fin 137→ℤ):Start ℤ:=
 extractScalarStart (fastStartupScalarQDP (padPrefix u))
theorem fastScalarPrefixCoreDP_eq (u:Fin 137→ℤ):fastScalarPrefixCoreDP u=fastScalarPrefixCore u:=by
 unfold fastScalarPrefixCoreDP fastScalarPrefixCore
 rw [fastStartupScalarQDP_eq]
def fastScalarCacheEntriesDP (v:Fin 364→ℤ)(keys:List ℤ):List (ℤ×Start ℤ):=
 keys.map (fun k=>(k,fastScalarPrefixCoreDP (actualPrefix v k)))
theorem fastScalarCacheEntriesDP_eq (v:Fin 364→ℤ)(keys:List ℤ):
 fastScalarCacheEntriesDP v keys=fastScalarCacheEntries v keys:=by
 unfold fastScalarCacheEntriesDP fastScalarCacheEntries
 simp only [fastScalarPrefixCoreDP_eq]
def fastCachedBankedLiteralDP (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):Quad ℤ:=
 let s:=prefixBank v 11
 let d:=spliceDeltaBank v
 let cache:=fastScalarCacheEntriesDP v (actualSelectorKeys v s)
 balancedFast ((List.range 1296).map fun j=>if hj:j<1296 then fastCachedBankedLeaf x T L v d s cache ⟨j,hj⟩ else neutral)
theorem fastCachedBankedLiteralDP_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):
 fastCachedBankedLiteralDP x T L v=fastCachedBankedLiteral x T L v:=by
 unfold fastCachedBankedLiteralDP fastCachedBankedLiteral
 simp only [fastScalarCacheEntriesDP_eq]
theorem fastCachedBankedLiteralDP_actual (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):
 fastCachedBankedLiteralDP x T L v=atlasLiteral_v2 x T L v:=by
 rw [fastCachedBankedLiteralDP_eq,fastCachedBankedLiteral_actual]
theorem fastCachedBankedLiteralDP_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (v:Fin 364→ℤ):err (fastCachedBankedLiteralDP x T L v)=0:=by
 rw [fastCachedBankedLiteralDP_eq]
 exact fastCachedBankedLiteral_valid φ U I W hu hi hw hw' x T L basis v
def fastCachedAtlas75DP {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):Fin 5→ℤ:=
 if hi':i.val<60 then
 atlas75Stage ⟨i.val,hi'⟩ (fastCachedBankedLiteralDP x T L (atlas75Gamma v))
 (fastCachedBankedLiteralDP_valid φ U I W hu hi hw hw' x T L basis (atlas75Gamma v)) (atlas75Tail v)
 else atlas75Line ⟨i.val-60,by omega⟩ (v 0) (v 1)
theorem fastCachedAtlas75DP_eq {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):
 fastCachedAtlas75DP φ U I W hu hi hw hw' x T L basis i v=atlas75FullActual φ U I W hu hi hw hw' x T L basis i v:=by
 unfold fastCachedAtlas75DP atlas75FullActual atlas75FullFromGamma
 split_ifs
 · exact atlas75Stage_congr _ (fastCachedBankedLiteralDP_actual x T L (atlas75Gamma v)) _ _ _
 · rfl
def fastPhysicalGamma364DP (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):ℤ×ℤ×ℤ×ℤ×ℤ:=
 let r:=gamma364Raw zero v
 gammaWithScalarStartupRaw (fastScalarPrefixCoreDP (v137 (localRawRead r 0))) zero x T L v
theorem fastPhysicalGamma364DP_eq (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):
 fastPhysicalGamma364DP zero x T L v=actualGamma364_v2 zero x T L v:=by
 rw [←fastPhysicalGamma364_eq]
 unfold fastPhysicalGamma364DP fastPhysicalGamma364
 dsimp only
 rw [fastScalarPrefixCoreDP_eq]
#print axioms fastPhysicalGamma364DP_eq
#print axioms fastScalarPrefixCoreDP_eq
#print axioms fastCachedBankedLiteralDP_actual
#print axioms fastCachedAtlas75DP_eq
end
end AtlasD6SourceMultiCRT



