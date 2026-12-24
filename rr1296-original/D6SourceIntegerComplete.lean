import D6SourceUniversalAdapter
import D6SourceUnguarded
import D6CleanTag1IntegerAllInputs
set_option linter.all false
namespace AtlasD6SourceUniversal
open AtlasD6SourceCell AtlasD6ActualIntegerAllInputs AtlasD6ActualIntOutput AtlasD6UniversalStart AtlasD6ExactStartAdapter AtlasD6PolyEmbed364 AtlasD6FinalNormalMap
noncomputable section
theorem sourceTag1_all_inputs (v:Fin 364→ℤ):
 4*(sourceOutQ v).2.2.2.1^3-(sourceOutQ v).2.2.1^6+(sourceOutQ v).2.1^6=(sourceOutQ v).1*(sourceOutQ v).2.2.2.2:=by
 let K:=AlgebraicClosure ℚ
 obtain ⟨u,hu⟩:=IsAlgClosed.exists_pow_nat_eq (2:K) (n:=3) (by decide)
 obtain ⟨i,hi⟩:=IsAlgClosed.exists_pow_nat_eq (-1:K) (n:=2) (by decide)
 obtain ⟨w,hw⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot K 3
 exact sourceUnguarded_all K (algebraMap ℚ K) u i w hu hi hw.pow_eq_one (hw.ne_one (by decide)) v
lemma sourceActualOut_same (v:Fin 364→ℤ):out (Qstart v)=sourceOutQ v:=by
 have hv:ScalarReflect (ev v):=⟨scalarSubring,ev_scalar_reflect v⟩
 rw [←evalStart,←map_out Pstart (ev v) hv,sourceSameOut,evalSourceOut]
theorem sourceTag1_integer_complete (v:Fin 364→ℤ):
 ∃ o:ℤ×ℤ×ℤ×ℤ×ℤ,tupleMap castQ o=sourceOutQ v ∧
 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2 :=by
 obtain ⟨s,hs⟩:=realStartInt v
 have hf:ScalarReflect castQ:=reflect_injective castQ (by intro a b h; change (a:ℚ)=(b:ℚ) at h; exact Int.cast_injective h)
 refine ⟨out s,?_,?_⟩
 · rw [map_out s castQ hf,hs,sourceActualOut_same]
 · apply cast_tuple_relation
   rw [map_out s castQ hf,hs,sourceActualOut_same]
   exact sourceTag1_all_inputs v
#print axioms sourceTag1_integer_complete
end
end AtlasD6SourceUniversal
