import D6SourceCoefficientScalarCacheKey
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6UniversalStart D6ActualAtlasJoin AtlasD6Tag1Ungarded AtlasD6SourceCell AtlasD6SourceLabel
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def lookupScalarCache (k:ℤ):List (ℤ×Start ℤ)→Option (Start ℤ)
 | []=>none
 | x::xs=>if x.1=k then some x.2 else lookupScalarCache k xs
def scalarCacheEntries (v:Fin 364→ℤ)(keys:List ℤ):List (ℤ×Start ℤ):=
 keys.map (fun k=>(k,scalarPrefixCore (actualPrefix v k)))
theorem lookupScalarCache_exact (v:Fin 364→ℤ)(keys:List ℤ)(k:ℤ)(hk:k∈keys):
 lookupScalarCache k (scalarCacheEntries v keys)=some (scalarPrefixCore (actualPrefix v k)):=by
 induction keys with
 | nil=>simp at hk
 | cons a as ih=>
   simp only [scalarCacheEntries,List.map_cons,lookupScalarCache]
   split
   · rename_i h;subst a;rfl
   · rename_i hne
     exact ih ((List.mem_cons.mp hk).resolve_left (fun h=>hne h.symm))
theorem cacheKey_idempotent (v:Fin 364→ℤ)(e:ℤ):scalarCacheKey v (scalarCacheKey v e)=scalarCacheKey v e:=by
 by_cases h:prefixFixed v <;> simp [scalarCacheKey,h]
def actualSelectorKeys (v:Fin 364→ℤ)(s:Vector ℤ (prefixCap 11)):List ℤ:=
 ((List.finRange 1296).map (fun j:Fin 1296=>scalarCacheKey v (s[j.val]'(by exact j.isLt)))).eraseDups
theorem actualSelectorKeys_mem (v:Fin 364→ℤ)(s:Vector ℤ (prefixCap 11))(j:Fin 1296):
 scalarCacheKey v (s[j.val]'(by exact j.isLt))∈actualSelectorKeys v s:=by
 unfold actualSelectorKeys
 rw [List.mem_eraseDups]
 exact List.mem_map.mpr ⟨j,by simp,rfl⟩
def readStartupCache (v:Fin 364→ℤ)(s:Vector ℤ (prefixCap 11))(tab:List (ℤ×Start ℤ))(j:Fin 1296):Start ℤ:=
 let k:=scalarCacheKey v (s[j.val]'(by exact j.isLt))
 match lookupScalarCache k tab with
 | some out=>out
 | none=>scalarPrefixCore (actualPrefix v k)
theorem readStartupCache_exact (v:Fin 364→ℤ)(s:Vector ℤ (prefixCap 11))(j:Fin 1296):
 readStartupCache v s (scalarCacheEntries v (actualSelectorKeys v s)) j=
 scalarPrefixCore (actualPrefix v (scalarCacheKey v (s[j.val]'(by exact j.isLt)))):=by
 unfold readStartupCache
 dsimp only
 rw [lookupScalarCache_exact _ _ _ (actualSelectorKeys_mem v s j)]
def scalarCachedLeaf (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (v:Fin 364→ℤ)(s:Vector ℤ (prefixCap 11))(tab:List (ℤ×Start ℤ))(j:Fin 1296):Quad ℤ:=
 D6AtlasNeutralActual.toQuad (gammaWithScalarStartup (readStartupCache v s tab j) (j.val==0)
   (x j) (T j) (L j) v (s[j.val]'(by exact j.isLt)))
attribute [local irreducible] actualGamma364_v2
theorem scalarCachedLeaf_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)
 (v:Fin 364→ℤ)(j:Fin 1296):
 scalarCachedLeaf x T L v (prefixBank v 11) (scalarCacheEntries v (actualSelectorKeys v (prefixBank v 11))) j=
 atlasLeaf_v2 x T L v j.val (atlasSelector v j.val):=by
 unfold scalarCachedLeaf atlasLeaf_v2
 rw [readStartupCache_exact]
 rw [gammaWithScalarStartup_eq _ _ _ _ _ _ _ (cacheKey_idempotent v _).symm]
 rw [prefixBankFinal v j]
 rw [dif_pos j.isLt]
def scalarCachedLiteral (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):Quad ℤ:=
 let s:=prefixBank v 11
 let cache:=scalarCacheEntries v (actualSelectorKeys v s)
 balancedFast ((List.range 1296).map fun j=>if hj:j<1296 then scalarCachedLeaf x T L v s cache ⟨j,hj⟩ else neutral)
theorem scalarCachedLiteral_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):
 scalarCachedLiteral x T L v=atlasLiteral_v2 x T L v:=by
 unfold scalarCachedLiteral atlasLiteral_v2 literal
 rw [balancedFast_eq _ (by simp),List.foldl_map]
 have h:∀j:Nat,j∈List.range 1296→
 (if hj:j<1296 then scalarCachedLeaf x T L v (prefixBank v 11) (scalarCacheEntries v (actualSelectorKeys v (prefixBank v 11))) ⟨j,hj⟩ else neutral)=
 atlasLeaf_v2 x T L v j (atlasSelector v j):=by
   intro j hj
   have hlt:=List.mem_range.mp hj
   rw [dif_pos hlt]
   exact scalarCachedLeaf_eq x T L v ⟨j,hlt⟩
 have hm:(List.range 1296).map (fun j=>if hj:j<1296 then scalarCachedLeaf x T L v (prefixBank v 11) (scalarCacheEntries v (actualSelectorKeys v (prefixBank v 11))) ⟨j,hj⟩ else neutral)=
 (List.range 1296).map (fun j=>atlasLeaf_v2 x T L v j (atlasSelector v j)):=List.map_congr_left h
 rw [←List.foldl_map,hm,List.foldl_map]
 rfl
#print axioms lookupScalarCache_exact
#print axioms actualSelectorKeys_mem
#print axioms readStartupCache_exact
#print axioms scalarCachedLiteral_eq
end
end AtlasD6SourceMultiCRT




