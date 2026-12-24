import D6SourceZeroTagWeightedUnguarded
import D6SourceGeneralLabelInteger
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6ActualIntegerAllInputs AtlasD6ActualIntOutput AtlasD6UniversalStart AtlasD6SourceUniversal AtlasD6ExactStartAdapter AtlasD6PolyEmbed364 AtlasD6FinalNormalMap
open GammaActualAllFixedNat
noncomputable section
theorem zeroWeighted_integer (v:Fin 364→ℤ)(negate sg:Bool)(k:Nat):
 ∃ o:ℤ×ℤ×ℤ×ℤ×ℤ,tupleMap castQ o=zeroWeightedOut (labelStartQ v) negate sg k:=by
 obtain ⟨s,hs⟩:=realStartInt v
 refine ⟨zeroWeightedOut s negate sg k,?_⟩
 rw [zeroWeightedOut_map s castQ,hs]
 rfl
theorem zeroWeighted_integer_all (v:Fin 364→ℤ)(negate sg:Bool)(k:Nat):
 ∃ o:ℤ×ℤ×ℤ×ℤ×ℤ,tupleMap castQ o=zeroWeightedOut (labelStartQ v) negate sg k ∧ 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2:=by
 obtain ⟨o,ho⟩:=zeroWeighted_integer v negate sg k
 refine ⟨o,ho,?_⟩
 apply cast_tuple_relation
 rw [ho]
 exact zeroWeightedAllRaw (RingHom.id ℚ) negate sg k v
#print axioms zeroWeighted_integer
#print axioms zeroWeighted_integer_all
end
end AtlasD6SourceLabel
