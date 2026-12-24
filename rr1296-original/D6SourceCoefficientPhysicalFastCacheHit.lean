import D6SourceCoefficientPhysicalFastAtlas75DP
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6UniversalStart AtlasD6ActualLowerSession D6ActualAtlasJoin AtlasD6SourceCell
noncomputable section
theorem lookupFastCacheDP_hit (v:Fin 364→ℤ)(keys:List ℤ)(k:ℤ)(hk:k∈keys):
 lookupScalarCache k (fastScalarCacheEntriesDP v keys)=some (fastScalarPrefixCoreDP (actualPrefix v k)):=by
 rw [fastScalarCacheEntriesDP_eq,fastScalarCacheEntries_eq,lookupScalarCache_exact _ _ _ hk,fastScalarPrefixCoreDP_eq,fastScalarPrefixCore_eq]
theorem allActualFastCacheDP_hit (v:Fin 364→ℤ)(s:Vector ℤ (prefixCap 11))(j:Fin 1296):
 let k:=scalarCacheKey v (s[j.val]'(by exact j.isLt))
 lookupScalarCache k (fastScalarCacheEntriesDP v (actualSelectorKeys v s))=some (fastScalarPrefixCoreDP (actualPrefix v k)):=by
 dsimp only
 exact lookupFastCacheDP_hit _ _ _ (actualSelectorKeys_mem v s j)
theorem actualDPRead_eq (v:Fin 364→ℤ)(s:Vector ℤ (prefixCap 11))(j:Fin 1296):
 fastReadStartupCache v s (fastScalarCacheEntriesDP v (actualSelectorKeys v s)) j=
 fastScalarPrefixCoreDP (actualPrefix v (scalarCacheKey v (s[j.val]'(by exact j.isLt)))):=by
 unfold fastReadStartupCache
 dsimp only
 rw [allActualFastCacheDP_hit]
#print axioms lookupFastCacheDP_hit
#print axioms actualDPRead_eq
end
end AtlasD6SourceMultiCRT

