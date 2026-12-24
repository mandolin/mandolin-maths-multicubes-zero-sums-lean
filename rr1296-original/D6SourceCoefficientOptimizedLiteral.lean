import D6SourceCoefficientBalancedJoint
namespace AtlasD6SourceMultiCRT
open AtlasD6Tag1Ungarded AtlasD6SourceCell AtlasD6SourceLabel D6ActualAtlasJoin
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def sharedDiff (v : Fin 364 → ℤ) (i:Fin 364):ℤ:=v i-atlasBase i
def sharedSplice (d:Fin 364→ℤ)(e:ℤ)(i:Fin 364):ℤ:=
 if 327 ≤ i.val ∧ i.val < 360 then (if i.val=359 then 1 else 0)
 else atlasBase i+d i*e
theorem sharedSplice_eq (v:Fin 364→ℤ)(e:ℤ):
 sharedSplice (sharedDiff v) e=D6AtlasNeutralActual.splice atlasBase v e:=rfl
def bitFactor (v:Fin 364→ℤ)(j h:Nat):ℤ:=
 let w:=v ⟨327+h%11,by omega⟩
 if j.testBit h then w else 1-w
def selectorPrefix (v:Fin 364→ℤ)(j:Nat):Nat→ℤ
 | 0=>1
 | k+1=>selectorPrefix v j k*bitFactor v j k
theorem selectorPrefix_prod (v:Fin 364→ℤ)(j k:Nat):
 selectorPrefix v j k=∏ h ∈ Finset.range k,bitFactor v j h:=by
 induction k with
 | zero=>simp [selectorPrefix]
 | succ k ih=>rw [selectorPrefix,ih,Finset.prod_range_succ]
theorem selectorPrefix_full (v:Fin 364→ℤ)(j:Nat):
 selectorPrefix v j 11=atlasSelector v j:=by
 rw [selectorPrefix_prod]
 unfold atlasSelector
 rw [←Fin.prod_univ_eq_prod_range]
 apply Finset.prod_congr rfl
 intro h hh
 have hlt:=h.isLt
 simp [bitFactor,Nat.mod_eq_of_lt hlt,hlt]
def optimizedLeaf (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ)(j:Nat):Quad ℤ:=
 if hj:j<1296 then
 let i:Fin 1296:=⟨j,hj⟩
 D6AtlasNeutralActual.toQuad (actualGamma364_v2 (j==0) (x i) (T i) (L i) (sharedSplice (sharedDiff v) (selectorPrefix v j 11)))
 else neutral
attribute [local irreducible] actualGamma364_v2
theorem optimizedLeaf_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ)(j:Nat):
 optimizedLeaf x T L v j=atlasLeaf_v2 x T L v j (atlasSelector v j):=by
 unfold optimizedLeaf atlasLeaf_v2
 split_ifs <;> simp [sharedSplice_eq,selectorPrefix_full]
def optimizedLiteral (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):Quad ℤ:=
 balanced ((List.range 1296).map (optimizedLeaf x T L v))
theorem optimizedLiteral_eq (x:Fin 1296→Tag)(T:(i:Fin 1296)→LabelBasis (labelRank (x i)))(L:Fin 1296→ColumnLayout)(v:Fin 364→ℤ):
 optimizedLiteral x T L v=atlasLiteral_v2 x T L v:=by
 unfold optimizedLiteral atlasLiteral_v2 literal
 rw [balanced_eq,List.foldl_map]
 simp only [optimizedLeaf_eq]
 rfl
#print axioms sharedSplice_eq
#print axioms selectorPrefix_full
#print axioms optimizedLeaf_eq
#print axioms optimizedLiteral_eq
end
end AtlasD6SourceMultiCRT


