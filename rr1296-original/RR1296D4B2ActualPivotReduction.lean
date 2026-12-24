import RR1296D4B2ActualPivotGeneric
import RR1296D4B2SourceLocalRat
import RR1296D4B2ActualFixedRawAdj
import RR1296D4B2PivotAuditNormFactors
namespace RR1296D4B2ActualPivotReduction
open RR1296D4B2SourceLocalRat RR1296D4B2MasterModSample RR1296D4B2MasterRawSixEval
set_option maxHeartbeats 350000
open RR1296D4B2ActualFixedRawAdj RR1296D4B2MasterFastRawMul
lemma gbar_source_eq (a:Raw):gbar a=sourceBar a:=rfl
lemma gm6_source_eq (a b:Raw):gm6 a b=fastMul a b:=rfl
lemma gt_source_eq (a:Raw):gt a=sourceT a:=by
 unfold gt sourceT
 rw [gbar_source_eq,gm6_source_eq]
lemma gadj_source_eq (a:Raw):gadj a=sourceAdj a:=by
 unfold gadj sourceAdj sourceConj
 rw [gbar_source_eq,gt_source_eq,gm6_source_eq]
lemma srcNorm_good (a:Raw)(ha:∀k,good (a k)):
 good (RR1296D4B2ActualFixedRawAdj.sourceN a):=by
 let A:Fin 6→localSubring:=fun k=>⟨a k,ha k⟩
 have E:((gn A:localSubring):ℚ)=gn a:=by simpa [A] using map_norm localSubring.subtype A
 change good (gn a)
 rw [←E]
 exact (gn A).property
lemma srcAdj_good (a:Raw)(ha:∀k,good (a k))(k:Fin 6):
 good (RR1296D4B2ActualFixedRawAdj.sourceAdj a k):=by
 let A:Fin 6→localSubring:=fun k=>⟨a k,ha k⟩
 have E:((gadj A k:localSubring):ℚ)=gadj a k:=by simpa [A] using map_adj localSubring.subtype A k
 rw [←gadj_source_eq]
 rw [←E]
 exact (gadj A k).property
lemma sourceNorm_reduce (a:Raw)(ha:∀k,good (a k)):
 modRat (RR1296D4B2ActualFixedRawAdj.sourceN a)=RR1296D4B2PivotAuditNormFactors.srcN (fun k=>modRat (a k)):=by
 let A:Fin 6→localSubring:=fun k=>⟨a k,ha k⟩
 have E:((gn A:localSubring):ℚ)=gn a:=by simpa [A] using map_norm localSubring.subtype A
 have H:=map_norm reduction A
 change modRat ((gn A:localSubring):ℚ)=gn (fun k=>modRat (a k)) at H
 rw [E] at H
 exact H
lemma actual_four_pivot_inverse_p_good (a:Raw)(ha:∀k,good (a k))
 (h:RR1296D4B2PivotAuditNormFactors.srcN (fun k=>modRat (a k))≠0)(k:Fin 6):
 good (RR1296D4B2ActualFixedRawAdj.sourceAdj a k/RR1296D4B2ActualFixedRawAdj.sourceN a):=by
 apply good_div_of_reduction _ _ (srcAdj_good a ha k)
 rw [sourceNorm_reduce a ha]
 exact h
#print axioms sourceNorm_reduce
#print axioms actual_four_pivot_inverse_p_good
end RR1296D4B2ActualPivotReduction



