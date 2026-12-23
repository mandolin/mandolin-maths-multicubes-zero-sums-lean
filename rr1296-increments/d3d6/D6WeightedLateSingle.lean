import D6LabelGuardRemoved
import D6GammaLink8
set_option linter.all false
namespace AtlasD6LabelGuardRemoved
open AtlasD6GammaRawFirst AtlasD6GammaLinkFinal AtlasD6GammaLink8 AtlasD6GammaLinkActual AtlasD6LabelFullOutput AtlasD6ActualIntegerAllInputs AtlasD6ActualIntOutput AtlasD6FinalNormalMap
open AtlasD6GenericLabelPacks AtlasD6GenericLabelBasis AtlasD6GenericActualStart AtlasD6LabelRootBank AtlasD6LabelResidual D6FormalActualPorts
open GammaActualAllFixedNat GammaActualFixedBasis GammaActualIntegralFixedHandoff
variable {K:Type*}[Field K][CharZero K]
noncomputable section
def weightedLateSingle (o:ℤ×ℤ×ℤ×ℤ×ℤ)(p:Fin 19→ℤ):Fin 5→ℤ:=
 output5 o.2.2.1 o.2.1 o.2.2.2.1 o.2.2.2.2 ![1,1,1,1,1,1,1,o.1] p
theorem weightedLateSingle_valid (o:ℤ×ℤ×ℤ×ℤ×ℤ)(p:Fin 19→ℤ)(h:rel o=0):
 sumCube (weightedLateSingle o p)=0:=by
 let ns:Fin 8→ℤ:=![1,1,1,1,1,1,1,o.1]
 have hn:prod8 ns=o.1:=by simp [ns,prod8,Fin.prod_univ_succ]
 have hr:4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2:=sub_eq_zero.mp h
 apply gamma_link8_int
 rw [hn]
 exact hr.trans (mul_comm _ _)
#print axioms weightedLateSingle_valid
theorem all_integer_weighted_single_five_cubes (x:Tag)(B:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(negate sg:Bool)(k:Nat)
 (φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (hOld:∀ v:Fin 364→ℤ, (∀j,ld x B v j≠0)→∀ a b:K,(a=U ∨ a=U*W ∨ a=U*W^2)→(b=I ∨ b= -I)→
 OldRows a b x (labAB x.n) (fixedStart a b (basisData B) (value φ (ld x B v)∘lAA x B (Qstart v) (ld x B v))))
 (v:Fin 364→ℤ)(p:Fin 19→ℤ):
 ∃ o:ℤ×ℤ×ℤ×ℤ×ℤ,tupleMap castQ o=lOut x B (Qstart v) negate sg k ∧ rel o=0 ∧
 sumCube (weightedLateSingle o p)=0:=by
 obtain ⟨o,ho,hr⟩:=all_integer_output_of_OldRows x B negate sg k φ U I W hu hi hw hw' hOld v
 exact ⟨o,ho,hr,weightedLateSingle_valid o p hr⟩
#print axioms all_integer_weighted_single_five_cubes

end
end AtlasD6LabelGuardRemoved