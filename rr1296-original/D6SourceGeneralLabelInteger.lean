import D6SourceGeneralLabelGuard
import D6SourceIntegerComplete
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6ActualIntegerAllInputs AtlasD6ActualIntOutput AtlasD6UniversalStart AtlasD6SourceUniversal AtlasD6ExactStartAdapter AtlasD6PolyEmbed364 AtlasD6FinalNormalMap
open GammaActualAllFixedNat
noncomputable section
theorem labelOut_integer (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ)(negate sg:Bool)(k:Nat):
 ∃ o:ℤ×ℤ×ℤ×ℤ×ℤ,tupleMap castQ o=labelOut (labelStartQ v) x T L negate sg k:=by
 obtain ⟨s,hs⟩:=realStartInt v
 have hf:ScalarReflect castQ:=reflect_injective castQ (by intro a b h;change (a:ℚ)=(b:ℚ) at h;exact Int.cast_injective h)
 refine ⟨labelOut s x T L negate sg k,?_⟩
 rw [labelOut_map s x T L castQ hf,hs]
 rfl
#print axioms labelOut_integer
end
end AtlasD6SourceLabel
