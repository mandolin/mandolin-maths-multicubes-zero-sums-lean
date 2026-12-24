import D6SourceCoefficientPhysicalScalarStart
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6UniversalStart D6ActualAtlasJoin AtlasD6Tag1Ungarded AtlasD6SourceCell AtlasD6SourceLabel AtlasD6SevenActual
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def fastScalarCacheEntries (v:Fin 364→ℤ)(keys:List ℤ):List (ℤ×Start ℤ):=
 keys.map (fun k=>(k,fastScalarPrefixCore (actualPrefix v k)))
theorem fastScalarCacheEntries_eq (v:Fin 364→ℤ)(keys:List ℤ):
 fastScalarCacheEntries v keys=scalarCacheEntries v keys:=by
 unfold fastScalarCacheEntries scalarCacheEntries
 simp only [fastScalarPrefixCore_eq]
def fastReadStartupCache (v:Fin 364→ℤ)(s:Vector ℤ (prefixCap 11))(tab:List (ℤ×Start ℤ))(j:Fin 1296):Start ℤ:=
 let k:=scalarCacheKey v (s[j.val]'(by exact j.isLt))
 match lookupScalarCache k tab with
 | some out=>out
 | none=>fastScalarPrefixCore (actualPrefix v k)
theorem fastReadStartupCache_eq (v:Fin 364→ℤ)(s:Vector ℤ (prefixCap 11))(tab:List (ℤ×Start ℤ))(j:Fin 1296):
 fastReadStartupCache v s tab j=readStartupCache v s tab j:=by
 unfold fastReadStartupCache readStartupCache
 simp only [fastScalarPrefixCore_eq]
 rfl
def fastCachedBankedLeaf (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (v:Fin 364→ℤ)(d:Vector ℤ 364)(s:Vector ℤ (prefixCap 11))(tab:List (ℤ×Start ℤ))(j:Fin 1296):Quad ℤ:=
 D6AtlasNeutralActual.toQuad (gammaWithScalarStartupRaw (fastReadStartupCache v s tab j) (j.val==0)
   (x j) (T j) (L j) (spliceBanked d (s[j.val]'(by exact j.isLt))))
theorem fastCachedBankedLeaf_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (v:Fin 364→ℤ)(d:Vector ℤ 364)(s:Vector ℤ (prefixCap 11))(tab:List (ℤ×Start ℤ))(j:Fin 1296):
 fastCachedBankedLeaf x T L v d s tab j=scalarCachedBankedLeaf x T L v d s tab j:=by
 unfold fastCachedBankedLeaf scalarCachedBankedLeaf
 rw [fastReadStartupCache_eq]
def fastCachedBankedLiteral (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):Quad ℤ:=
 let s:=prefixBank v 11
 let d:=spliceDeltaBank v
 let cache:=fastScalarCacheEntries v (actualSelectorKeys v s)
 balancedFast ((List.range 1296).map fun j=>if hj:j<1296 then fastCachedBankedLeaf x T L v d s cache ⟨j,hj⟩ else neutral)
theorem fastCachedBankedLiteral_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):
 fastCachedBankedLiteral x T L v=scalarCachedBankedLiteral x T L v:=by
 unfold fastCachedBankedLiteral scalarCachedBankedLiteral
 simp only [fastScalarCacheEntries_eq,fastCachedBankedLeaf_eq]
theorem fastCachedBankedLiteral_actual (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):
 fastCachedBankedLiteral x T L v=atlasLiteral_v2 x T L v:=by
 rw [fastCachedBankedLiteral_eq,scalarCachedBankedLiteral_eq]
theorem fastCachedBankedLiteral_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (v:Fin 364→ℤ):err (fastCachedBankedLiteral x T L v)=0:=by
 rw [fastCachedBankedLiteral_eq]
 exact scalarCachedBankedLiteral_valid φ U I W hu hi hw hw' x T L basis v
def fastCachedAtlas75 {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):Fin 5→ℤ:=
 if hi':i.val<60 then
 atlas75Stage ⟨i.val,hi'⟩ (fastCachedBankedLiteral x T L (atlas75Gamma v))
 (fastCachedBankedLiteral_valid φ U I W hu hi hw hw' x T L basis (atlas75Gamma v)) (atlas75Tail v)
 else atlas75Line ⟨i.val-60,by omega⟩ (v 0) (v 1)
theorem fastCachedAtlas75_eq {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (basis:∀i:Fin 1296,i.val≠0→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b (x i) (generalAB (labelRank (x i))) (fun j=>fixedEval a b (generalBasis (labelRank (x i)) (T i)) j k))
 (i:Fin 75)(v:Fin 490→ℤ):
 fastCachedAtlas75 φ U I W hu hi hw hw' x T L basis i v=atlas75FullActual φ U I W hu hi hw hw' x T L basis i v:=by
 unfold fastCachedAtlas75 atlas75FullActual atlas75FullFromGamma
 split_ifs
 · exact atlas75Stage_congr _ (fastCachedBankedLiteral_actual x T L (atlas75Gamma v)) _ _ _
 · rfl
#print axioms fastCachedBankedLiteral_actual
#print axioms fastCachedAtlas75_eq
end
end AtlasD6SourceMultiCRT

