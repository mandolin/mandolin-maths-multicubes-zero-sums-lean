import D6SourceMixedIntegerStart
import D6SourceMultiIntegerAllRaw
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6FinalNormalMap AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6GammaLinkFinal AtlasD6GammaRawFirst AtlasD6GammaTag1Late AtlasD6ActualIntegerAllInputs AtlasD6ActualIntOutput AtlasD6UniversalStart AtlasD6SourceUniversal AtlasD6Tag1Ungarded
open GammaActualAllFixedNat
noncomputable section
variable {m:Nat} {K:Type*}[Field K][CharZero K]
theorem mixedIntegerLift (z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)(v:MultiRaw m→ℤ):
 ∃ o:ℤ×ℤ×ℤ×ℤ×ℤ,tupleMap castQ o=mixedOutSourceQ z x T L negate sg wt v:=by
 let s:=fun i:Fin m=>Classical.choose (realStartInt (localRawRead v i))
 have hs:mapStart castQ∘s=(fun i=>labelStartQ (localRawRead v i)):=by
   funext i
   exact Classical.choose_spec (realStartInt (localRawRead v i))
 let r:=fun k:Fin (57+44*m)=>v (Sum.inr k)
 have hf:ScalarReflect castQ:=reflect_injective castQ (by intro a b h;change (a:ℚ)=(b:ℚ) at h;exact Int.cast_injective h)
 refine ⟨mixedOutFromStarts s r z x T L negate sg wt,?_⟩
 rw [mixedOutFromStarts_map castQ hf,hs]
 rfl
def mixedOutActualZ (z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)(v:MultiRaw m→ℤ):ℤ×ℤ×ℤ×ℤ×ℤ:=
 let o:=mixedOutSourceQ z x T L negate sg wt v
 (o.1.num,o.2.1.num,o.2.2.1.num,o.2.2.2.1.num,o.2.2.2.2.num)
theorem mixedOutActualZ_integer_and_valid (φ:ℚ→+*K)(U Ii W:K)(hu:U^3=2)(hi:Ii^2= -1)(hw:W^3=1)(hw':W≠1)
 (i0:Fin m)(z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (old:∀i (v:Fin 364→ℤ),q v≠0→(∀j,mdActual (z i) (x i) (T i) (L i) v j≠0)→z i=false→LabelOld (x i) (T i) (L i) v φ U Ii W)
 (v:MultiRaw m→ℤ):
 tupleMap castQ (mixedOutActualZ z x T L negate sg wt v)=mixedOutSourceQ z x T L negate sg wt v ∧
 defect (mixedOutActualZ z x T L negate sg wt v)=0:=by
 obtain ⟨o,ho⟩:=mixedIntegerLift z x T L negate sg wt v
 have he:mixedOutActualZ z x T L negate sg wt v=o:=by
   unfold mixedOutActualZ
   rw [←ho]
   simp [tupleMap,castQ]
 rw [he]
 refine ⟨ho,?_⟩
 apply (show Function.Injective castQ from Int.cast_injective)
 rw [defect_map,ho,map_zero]
 exact mixedOutSourceQ_allRaw φ U Ii W hu hi hw hw' i0 z x T L negate sg wt old v
theorem mixedOutActualZ_late19 (φ:ℚ→+*K)(U Ii W:K)(hu:U^3=2)(hi:Ii^2= -1)(hw:W^3=1)(hw':W≠1)
 (i0:Fin m)(z:Fin m→Bool)(x:Fin m→Tag)(T:(i:Fin m)→LabelBasis (labelRank (x i)))(L:Fin m→ColumnLayout)
 (negate:Bool)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (old:∀i (v:Fin 364→ℤ),q v≠0→(∀j,mdActual (z i) (x i) (T i) (L i) v j≠0)→z i=false→LabelOld (x i) (T i) (L i) v φ U Ii W)
 (v:MultiRaw m→ℤ)(p:Fin 19→ℤ):
 sumCube (late19 (mixedOutActualZ z x T L negate sg wt v) p)=0:=by
 have h:=(mixedOutActualZ_integer_and_valid φ U Ii W hu hi hw hw' i0 z x T L negate sg wt old v).2
 unfold late19
 apply gamma_link_int
 exact (by
   have h:=sub_eq_zero.mp h
   simpa [one_mul,mul_comm] using h)
#print axioms mixedOutActualZ_integer_and_valid
#print axioms mixedOutActualZ_late19
end
end AtlasD6SourceMultiCRT

