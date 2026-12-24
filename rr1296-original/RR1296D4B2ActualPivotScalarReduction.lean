import RR1296D4B2ActualRawPivotGood
import RR1296D4B2SourceLocalRatInv
namespace RR1296D4B2ActualPivotScalarReduction
open GammaActualKxLane RR1296D4B2SourceLocalRat RR1296D4B2SourceLocalRatInv RR1296D4B2MasterModSample RR1296D4B2MasterRawSixEval RR1296D4B2MasterFastRawMul RR1296D4B2ActualFixedRawAdj RR1296D4B2ActualPivotReduction RR1296D4B2ActualRawPivotGood
set_option maxHeartbeats 1800000
def reduceRaw (a:Raw):Fin 6→Sample:=fun k=>modRat (a k)
lemma reduceRaw_mul (a b:Raw)(ha:goodRaw a)(hb:goodRaw b)(k:Fin 6):
 reduceRaw (fastMul a b) k=gm6 (reduceRaw a) (reduceRaw b) k:=by
 let A:Fin 6→localSubring:=fun j=>⟨a j,ha j⟩
 let B:Fin 6→localSubring:=fun j=>⟨b j,hb j⟩
 have E:((gm6 A B k:localSubring):ℚ)=gm6 a b k:=by simpa [A,B] using map_gm6 localSubring.subtype A B k
 have H:=map_gm6 reduction A B k
 change modRat ((gm6 A B k:localSubring):ℚ)=gm6 (reduceRaw a) (reduceRaw b) k at H
 rw [E] at H
 exact H
lemma gm6_rawMul (a b:Fin 6→Sample):gm6 a b=rawMul a b:=by
 funext k
 fin_cases k <;> simp [gm6,gm3,glo,ghi,rawMul,rawIndex,rawFactor,Fin.sum_univ_succ] <;> ring
lemma modRaw_as_value (a:Raw):value (42704:Sample) 17682 (reduceRaw a)=modRaw a:=by
 rw [modRaw_formula]
 unfold value mon reduceRaw
 apply Finset.sum_congr rfl
 intro k _
 ring
lemma modRaw_mul (a b:Raw)(ha:goodRaw a)(hb:goodRaw b):
 modRaw (fastMul a b)=modRaw a*modRaw b:=by
 rw [←modRaw_as_value,←modRaw_as_value,←modRaw_as_value]
 have H:reduceRaw (fastMul a b)=rawMul (reduceRaw a) (reduceRaw b):=by
  rw [←gm6_rawMul]
  funext k;exact reduceRaw_mul a b ha hb k
 rw [H]
 exact actual_raw_low_embedding 42704 17682 (by decide) (by decide) (reduceRaw a) (reduceRaw b)
lemma modRaw_sub (a b:Raw)(ha:goodRaw a)(hb:goodRaw b):
 modRaw (a-b)=modRaw a-modRaw b:=by
 simp only [modRaw,Pi.sub_apply,modRat_sub _ _ (ha _) (hb _)]
 ring
lemma modRaw_rat (x:ℚ):modRaw (ratRaw x)=modRat x:=by
 simp [modRaw,ratRaw,modRat_zero]
lemma modRaw_sourceInv (a:Raw)(ha:goodRaw a)
 (hN:RR1296D4B2PivotAuditNormFactors.srcN (reduceRaw a)≠0):
 modRaw (sourceInv a)=(modRaw a)⁻¹:=by
 have hn:modRat (sourceN a)≠0:=by rw [sourceNorm_reduce a ha];exact hN
 have hA:goodRaw (sourceAdj a):=srcAdj_good a ha
 have hS:good (sourceN a):=srcNorm_good a ha
 have H:=modRaw_mul a (sourceAdj a) ha hA
 rw [sourceAdj_raw,modRaw_rat] at H
 have ha':modRaw a≠0:=by intro he;rw [he,zero_mul] at H;exact hn H
 have E:modRaw (sourceInv a)=modRaw (sourceAdj a)/modRat (sourceN a):=by
  unfold modRaw sourceInv
  rw [modRat_div _ _ (hA 0) hS hn,modRat_div _ _ (hA 1) hS hn,modRat_div _ _ (hA 2) hS hn,
      modRat_div _ _ (hA 3) hS hn,modRat_div _ _ (hA 4) hS hn,modRat_div _ _ (hA 5) hS hn]
  ring
 rw [E]
 field_simp [ha',hn]
 linear_combination -H
#print axioms reduceRaw_mul
#print axioms modRaw_mul
#print axioms modRaw_sourceInv
end RR1296D4B2ActualPivotScalarReduction
