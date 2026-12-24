import D6SourceGeneralLabelUnguarded
import D6GammaTag1Late
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6SourceUniversal AtlasD6GammaLinkFinal AtlasD6GammaRawFirst AtlasD6GammaTag1Late AtlasD6FinalNormalMap AtlasD6PortMap AtlasD6ActualIntOutput AtlasD6ActualLowerSession
open GammaActualAllFixedNat
noncomputable section
variable (x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
def labelOutZ (v:Fin 364→ℤ):ℤ×ℤ×ℤ×ℤ×ℤ:=
 let o:=labelOut (labelStartQ v) x T L false false 0
 (o.1.num,o.2.1.num,o.2.2.1.num,o.2.2.2.1.num,o.2.2.2.2.num)
theorem label_integer_complete {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (old:∀v:Fin 364→ℤ,q v≠0→(∀j,ldActual x T L v j≠0)→LabelOld x T L v φ U I W)(v:Fin 364→ℤ):
 ∃ o:ℤ×ℤ×ℤ×ℤ×ℤ,tupleMap castQ o=labelOut (labelStartQ v) x T L false false 0 ∧
 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2:=by
 obtain ⟨o,ho⟩:=labelOut_integer x T L v false false 0
 refine ⟨o,ho,?_⟩
 apply cast_tuple_relation
 rw [ho]
 exact labelAllRaw_conditional x T L φ U I W hu hi hw hw' old v
theorem label_late_all {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (old:∀v:Fin 364→ℤ,q v≠0→(∀j,ldActual x T L v j≠0)→LabelOld x T L v φ U I W)(v:Fin 364→ℤ)(p:Fin 19→ℤ):
 sumCube (late19 (labelOutZ x T L v) p)=0:=by
 obtain ⟨o,ho,hr⟩:=label_integer_complete x T L φ U I W hu hi hw hw' old v
 have he:labelOutZ x T L v=o:=by
   unfold labelOutZ
   rw [←ho]
   simp [tupleMap,castQ]
 rw [he]
 unfold late19
 apply gamma_link_int
 simpa [one_mul,mul_comm o.1 o.2.2.2.2] using hr
def labelActual383 (r:Fin 383→ℤ):Fin 5→ℤ:=late19 (labelOutZ x T L (fun i=>r ⟨i.val,by omega⟩)) (fun i=>r ⟨i.val+364,by omega⟩)
theorem label_actual383_conditional {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (old:∀v:Fin 364→ℤ,q v≠0→(∀j,ldActual x T L v j≠0)→LabelOld x T L v φ U I W)(r:Fin 383→ℤ):sumCube (labelActual383 x T L r)=0:=label_late_all x T L φ U I W hu hi hw hw' old _ _
#print axioms label_actual383_conditional
end
end AtlasD6SourceLabel