import D6SourceCoefficientScalarCacheBank
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6UniversalStart D6ActualAtlasJoin AtlasD6Tag1Ungarded AtlasD6SourceCell AtlasD6SourceLabel AtlasD6SevenActual
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def gammaWithScalarStartupRaw (s:Start ℤ)(zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):ℤ×ℤ×ℤ×ℤ×ℤ:=
 let r:=gamma364Raw zero v
 mixedOutFromStarts (fun _:Fin 1=>rebaseStart s (localRawRead r 0)) (fun j=>r (Sum.inr j))
 (fun _=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>1)
theorem gammaWithScalarStartupRaw_splice (s:Start ℤ)(zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ)(e:ℤ):
 gammaWithScalarStartupRaw s zero x T L (D6AtlasNeutralActual.splice atlasBase v e)=gammaWithScalarStartup s zero x T L v e:=rfl
def scalarCachedBankedLeaf (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (v:Fin 364→ℤ)(d:Vector ℤ 364)(s:Vector ℤ (prefixCap 11))(tab:List (ℤ×Start ℤ))(j:Fin 1296):Quad ℤ:=
 D6AtlasNeutralActual.toQuad (gammaWithScalarStartupRaw (readStartupCache v s tab j) (j.val==0)
   (x j) (T j) (L j) (spliceBanked d (s[j.val]'(by exact j.isLt))))
theorem scalarCachedBankedLeaf_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (v:Fin 364→ℤ)(s:Vector ℤ (prefixCap 11))(tab:List (ℤ×Start ℤ))(j:Fin 1296):
 scalarCachedBankedLeaf x T L v (spliceDeltaBank v) s tab j=scalarCachedLeaf x T L v s tab j:=by
 unfold scalarCachedBankedLeaf scalarCachedLeaf
 rw [spliceBanked_eq,gammaWithScalarStartupRaw_splice]
def scalarCachedBankedLiteral (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):Quad ℤ:=
 let s:=prefixBank v 11
 let d:=spliceDeltaBank v
 let cache:=scalarCacheEntries v (actualSelectorKeys v s)
 balancedFast ((List.range 1296).map fun j=>if hj:j<1296 then scalarCachedBankedLeaf x T L v d s cache ⟨j,hj⟩ else neutral)
theorem scalarCachedBankedLiteral_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):
 scalarCachedBankedLiteral x T L v=atlasLiteral_v2 x T L v:=by
 rw [←scalarCachedLiteral_eq]
 unfold scalarCachedBankedLiteral scalarCachedLiteral
 simp only [scalarCachedBankedLeaf_eq]
#print axioms scalarCachedBankedLiteral_eq
theorem scalarCachedBankedLiteral_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (v:Fin 364→ℤ):err (scalarCachedBankedLiteral x T L v)=0:=by
 rw [scalarCachedBankedLiteral_eq]
 exact atlasLiteral_v2_valid φ U I W hu hi hw hw' x T L basis v
def scalarCachedAtlas75 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):Fin 5→ℤ:=
 if hi':i.val<60 then
 atlas75Stage ⟨i.val,hi'⟩ (scalarCachedBankedLiteral x T L (atlas75Gamma v))
 (scalarCachedBankedLiteral_valid φ U I W hu hi hw hw' x T L basis (atlas75Gamma v)) (atlas75Tail v)
 else atlas75Line ⟨i.val-60,by omega⟩ (v 0) (v 1)
theorem scalarCachedAtlas75_eq {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):
 scalarCachedAtlas75 φ U I W hu hi hw hw' x T L basis i v=atlas75FullActual φ U I W hu hi hw hw' x T L basis i v:=by
 unfold scalarCachedAtlas75 atlas75FullActual atlas75FullFromGamma
 split_ifs
 · exact atlas75Stage_congr _ (scalarCachedBankedLiteral_eq x T L (atlas75Gamma v)) _ _ _
 · rfl
#print axioms scalarCachedAtlas75_eq
end
end AtlasD6SourceMultiCRT

