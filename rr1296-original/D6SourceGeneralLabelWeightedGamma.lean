import D6SourceGeneralLabelWeightedUnguarded
import D6GammaTag1Late
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6SourceUniversal AtlasD6GammaLinkFinal AtlasD6GammaRawFirst AtlasD6GammaTag1Late AtlasD6FinalNormalMap AtlasD6PortMap AtlasD6ActualIntOutput AtlasD6ActualLowerSession AtlasD6ActualIntegerAllInputs AtlasD6ExactStartAdapter
open GammaActualAllFixedNat
noncomputable section
variable (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
def labelWeightedOutZ (negate sg:Bool)(k:Nat)(v:Fin 364→ℤ):ℤ×ℤ×ℤ×ℤ×ℤ:=
 let o:=labelWeightedOut (labelStartQ v) x T L negate sg k
 (o.1.num,o.2.1.num,o.2.2.1.num,o.2.2.2.1.num,o.2.2.2.2.num)
theorem label_weighted_integer_complete {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)(negate sg:Bool)(k:Nat)
 (old:∀v:Fin 364→ℤ,q v≠0→(∀j,ldActual x T L v j≠0)→LabelOld x T L v φ U I W)(v:Fin 364→ℤ):
 ∃ o:ℤ×ℤ×ℤ×ℤ×ℤ,tupleMap castQ o=labelWeightedOut (labelStartQ v) x T L negate sg k ∧
 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2:=by
 obtain ⟨s,hs⟩:=realStartInt v
 have hf:ScalarReflect castQ:=reflect_injective castQ (by intro a b h;change (a:ℚ)=(b:ℚ) at h;exact Int.cast_injective h)
 let o:=labelWeightedOut s x T L negate sg k
 have ho:tupleMap castQ o=labelWeightedOut (labelStartQ v) x T L negate sg k:=by
   unfold o
   rw [labelWeightedOut_map s x T L castQ hf,hs]
   rfl
 refine ⟨o,ho,?_⟩
 apply cast_tuple_relation
 rw [ho]
 exact labelWeightedAllRaw_conditional x T L φ U I W hu hi hw hw' negate sg k old v
theorem label_weighted_late_all {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)(negate sg:Bool)(k:Nat)
 (old:∀v:Fin 364→ℤ,q v≠0→(∀j,ldActual x T L v j≠0)→LabelOld x T L v φ U I W)(v:Fin 364→ℤ)(p:Fin 19→ℤ):
 sumCube (late19 (labelWeightedOutZ x T L negate sg k v) p)=0:=by
 obtain ⟨o,ho,hr⟩:=label_weighted_integer_complete x T L φ U I W hu hi hw hw' negate sg k old v
 have he:labelWeightedOutZ x T L negate sg k v=o:=by
   unfold labelWeightedOutZ
   rw [←ho]
   simp [tupleMap,castQ]
 rw [he]
 unfold late19
 apply gamma_link_int
 simpa [one_mul,mul_comm o.1 o.2.2.2.2] using hr
def labelWeightedActual383 (negate sg:Bool)(k:Nat)(r:Fin 383→ℤ):Fin 5→ℤ:=late19 (labelWeightedOutZ x T L negate sg k (fun i=>r ⟨i.val,by omega⟩)) (fun i=>r ⟨i.val+364,by omega⟩)
theorem label_weighted_actual383_conditional {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)(negate sg:Bool)(k:Nat)
 (old:∀v:Fin 364→ℤ,q v≠0→(∀j,ldActual x T L v j≠0)→LabelOld x T L v φ U I W)(r:Fin 383→ℤ):sumCube (labelWeightedActual383 x T L negate sg k r)=0:=label_weighted_late_all x T L φ U I W hu hi hw hw' negate sg k old _ _
#print axioms label_weighted_actual383_conditional
end
end AtlasD6SourceLabel