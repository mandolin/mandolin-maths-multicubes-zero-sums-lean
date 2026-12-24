import D6SourceSevenFinalActualInt
import D6SourceSevenJetMapActual
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial AtlasD6SevenInterface
noncomputable local instance sgInputCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
def sgIntAssign (H S Z:ℤ)(tail:Fin 149→ℤ):Fin 3⊕Fin 149→ℤ:=
 Sum.elim (![H,S,Z]) tail
noncomputable def sgIntEval (n H S Z Q:ℤ)(tail:Fin 149→ℤ)(hq:4*Z^3-S^6+H^6=n*Q):SevenGammaR→+*ℤ:=
 interfaceEval (gammaP (Fin 149) ℤ) (MvPolynomial.eval (sgIntAssign H S Z tail)) n Q (by
  rw [←hq];simp [gammaP,sgIntAssign])
theorem sgIntEval_tail (n H S Z Q:ℤ)(tail:Fin 149→ℤ)(hq:4*Z^3-S^6+H^6=n*Q)(j:Fin 149):
 sgIntEval n H S Z Q tail hq (sgTail j)=tail j:=by
 unfold sgIntEval sgTail
 rw [interfaceEval_base]
 simp [sgIntAssign]
theorem sgIntEval_n (n H S Z Q:ℤ)(tail:Fin 149→ℤ)(hq:4*Z^3-S^6+H^6=n*Q):
 sgIntEval n H S Z Q tail hq sgN=n:=interfaceEval_n _ _ _ _ _
theorem sgIntEval_q (n H S Z Q:ℤ)(tail:Fin 149→ℤ)(hq:4*Z^3-S^6+H^6=n*Q):
 sgIntEval n H S Z Q tail hq sgQ=Q:=interfaceEval_q _ _ _ _ _
theorem sgIntEval_hsz (n H S Z Q:ℤ)(tail:Fin 149→ℤ)(hq:4*Z^3-S^6+H^6=n*Q):
 sgIntEval n H S Z Q tail hq sgH=H ∧ sgIntEval n H S Z Q tail hq sgS=S ∧ sgIntEval n H S Z Q tail hq sgZ=Z:=by
 unfold sgIntEval sgH sgS sgZ
 rw [interfaceEval_base,interfaceEval_base,interfaceEval_base]
 simp [sgIntAssign]
theorem sgIntEval_scale (n H S Z Q:ℤ)(tail:Fin 149→ℤ)(hq:4*Z^3-S^6+H^6=n*Q):
 sgIntEval n H S Z Q tail hq sgScale=tail 148:=sgIntEval_tail _ _ _ _ _ _ _ _
noncomputable def sgActualSeven149 (n H S Z Q:ℤ)(tail:Fin 149→ℤ)(hq:4*Z^3-S^6+H^6=n*Q)(tag:Fin 16)(pos:Bool):Fin 5→ℤ:=
 sgActualIntOut (sgIntEval n H S Z Q tail hq) tag pos
theorem sgActualSeven149_valid (n H S Z Q:ℤ)(tail:Fin 149→ℤ)(hq:4*Z^3-S^6+H^6=n*Q)(tag:Fin 16)(pos:Bool):
 cube (sgActualSeven149 n H S Z Q tail hq tag pos)=0:=sgActualIntOut_valid _ _ _
theorem sgActualSeven149_fixedDen (n H S Z Q:ℤ)(tail:Fin 149→ℤ)(hq:4*Z^3-S^6+H^6=n*Q)(tag:Fin 16)(pos:Bool)(j:Fin 5):
 sevenK∣∑ i:Fin 7,tail (Fin.ofNat 149 (141+i.val))*sgIntEval n H S Z Q tail hq (sgLocalCutQ tag pos i j):=by
 have h:=sgActualInt_weighted_exact (sgIntEval n H S Z Q tail hq) tag pos j
 unfold weighted sgBez at h
 simpa only [map_sum,map_mul,sgIntEval_tail] using h
theorem sgActualSeven149_apply (n H S Z Q:ℤ)(tail:Fin 149→ℤ)(hq:4*Z^3-S^6+H^6=n*Q)(tag:Fin 16)(pos:Bool)(j:Fin 5):
 sgActualSeven149 n H S Z Q tail hq tag pos j=
 tail 148*((∑ i:Fin 7,tail (Fin.ofNat 149 (141+i.val))*sgIntEval n H S Z Q tail hq (sgLocalCutQ tag pos i j))/sevenK):=by
 unfold sgActualSeven149 sgActualIntOut weighted sgBez
 simp only [sgIntEval_scale,map_sum,map_mul,sgIntEval_tail]
#print axioms sgIntEval_hsz
#print axioms sgActualSeven149_valid
#print axioms sgActualSeven149_fixedDen
#print axioms sgActualSeven149_apply
end AtlasD6SevenActual
