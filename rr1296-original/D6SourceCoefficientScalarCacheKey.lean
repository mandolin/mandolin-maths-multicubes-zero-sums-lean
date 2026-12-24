import D6SourceCoefficientScalarPrefixCache
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6ActualLowerSession AtlasD6UniversalStart AtlasD6SourceLabel AtlasD6SourceCell AtlasD6Tag1Ungarded
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def actualPrefix (v:Fin 364→ℤ)(e:ℤ):Fin 137→ℤ:=
 v137 (D6AtlasNeutralActual.splice atlasBase v e)
theorem actualPrefix_read (v:Fin 364→ℤ)(e:ℤ)(i:Fin 137):
 actualPrefix v e i=atlasBase ⟨i.val,by omega⟩+(v ⟨i.val,by omega⟩-atlasBase ⟨i.val,by omega⟩)*e:=by
 simp [actualPrefix,v137,D6AtlasNeutralActual.splice,show ¬327 ≤ i.val by omega]
theorem actualRawPrefix (zero:Bool)(v:Fin 364→ℤ)(e:ℤ):
 v137 (localRawRead (gamma364Raw zero (D6AtlasNeutralActual.splice atlasBase v e)) 0)=actualPrefix v e:=by
 funext i
 change localRawRead (gamma364Raw zero (D6AtlasNeutralActual.splice atlasBase v e)) 0 ⟨i.val,by omega⟩=_
 rw [gamma364Raw_active _ _ _ (by change i.val < 263 ∧ (zero=false ∨ i.val < 137 ∨ 143 ≤ i.val); have:=i.isLt;omega)]
 rfl
abbrev prefixFixed (v:Fin 364→ℤ):Prop:=∀i:Fin 137,v ⟨i.val,by omega⟩=atlasBase ⟨i.val,by omega⟩
def scalarCacheKey (v:Fin 364→ℤ)(e:ℤ):ℤ:=if prefixFixed v then 0 else e
theorem scalarCacheKey_exact (v:Fin 364→ℤ)(e f:ℤ):
 scalarCacheKey v e=scalarCacheKey v f ↔ actualPrefix v e=actualPrefix v f:=by
 by_cases h:prefixFixed v
 · simp only [scalarCacheKey,if_pos h,eq_self,true_iff]
   funext i
   rw [actualPrefix_read,actualPrefix_read,h i]
   ring
 · simp only [scalarCacheKey,if_neg h]
   constructor
   · intro he;rw [he]
   · intro hEq
     obtain ⟨i,hi⟩:=not_forall.mp h
     have he:=congrFun hEq i
     rw [actualPrefix_read,actualPrefix_read] at he
     have hd:v ⟨i.val,by omega⟩-atlasBase ⟨i.val,by omega⟩≠0:=sub_ne_zero.mpr hi
     have hm:(v ⟨i.val,by omega⟩-atlasBase ⟨i.val,by omega⟩)*e=(v ⟨i.val,by omega⟩-atlasBase ⟨i.val,by omega⟩)*f:=by omega
     exact mul_left_cancel₀ hd hm
def gammaWithScalarStartup (s:Start ℤ)(zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ)(e:ℤ):ℤ×ℤ×ℤ×ℤ×ℤ:=
 let r:=gamma364Raw zero (D6AtlasNeutralActual.splice atlasBase v e)
 mixedOutFromStarts (fun _:Fin 1=>rebaseStart s (localRawRead r 0)) (fun j=>r (Sum.inr j))
 (fun _=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>1)
attribute [local irreducible] mixedOutFromStarts scalarPrefixCore
theorem gammaWithScalarStartup_eq (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ)(e f:ℤ)(h:scalarCacheKey v e=scalarCacheKey v f):
 gammaWithScalarStartup (scalarPrefixCore (actualPrefix v f)) zero x T L v e=
 actualGamma364_v2 zero x T L (D6AtlasNeutralActual.splice atlasBase v e):=by
 have hp:actualPrefix v f=actualPrefix v e:=((scalarCacheKey_exact v e f).mp h).symm
 have hs:rebaseStart (scalarPrefixCore (actualPrefix v f)) (localRawRead (gamma364Raw zero (D6AtlasNeutralActual.splice atlasBase v e)) 0)=
    mapStart (Polynomial.evalRingHom e) (actualStartupLine zero v):=by
   rw [hp,←actualRawPrefix zero v e,scalarPrefixCore_exact,actualStartupLine_eval]
   rfl
 unfold gammaWithScalarStartup
 dsimp only
 rw [hs]
 exact gammaFromStartupLine_eval zero x T L v e
#print axioms actualRawPrefix
#print axioms scalarCacheKey_exact
#print axioms gammaWithScalarStartup_eq
end
end AtlasD6SourceMultiCRT



