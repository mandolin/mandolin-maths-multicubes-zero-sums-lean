import RR1296D4B2AuditPLURadixOnlyData
import RR1296D4B2AuditPLURadixOnlyPilot
import RR1296D4B2AuditPLURadixOnlyOldRow
import RR1296D4B2AuditPLURadixOnlyProduct0
import RR1296D4B2AuditPLURadixOnlyProduct1
import RR1296D4B2AuditPLURadixOnlyProduct2
import RR1296D4B2AuditPLURadixOnlyProduct3
import RR1296D4B2AuditPLURadixOnlyShape
import RR1296D4B2AuditPLURadixSplit
namespace RR1296D4B2AuditPLURadixOnlyFinal
open RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLURadixOnlyData RR1296D4B2AuditPLURadixOnlyShape RR1296D4B2AuditPLURadixSplit RR1296D4B2AuditPLUTail RR1296D4B2AuditPLUTailTruncate RR1296D4B2AuditMasterCache RR1296D4B2AuditComputableMatrix RR1296D4B2AuditSourceLift RR1296D4B2ActualLabelFrozenRawMatrix RR1296D4B2AuditPLUActualSource RR1296D4B2AuditPLUTrace RR1296D4B2AuditPLUPlanIndices RR1296D4B2ActualRawSourceScan RR1296D4B2ActualLabelBasisScale RR1296D4B2ActualGeneralLabelShape
set_option maxHeartbeats 1500000
lemma all_factor (r:Fin f)(c:Fin n):cachedMatrix radixLabel (pF r) c=tailExp PL PU r.val c.val 0 f:=by
 fin_cases r
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.actual_row0 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.actual_row1 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.actual_row2 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.actual_row3 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.actual_row4 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.actual_row5 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.actual_row6 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.actual_row7 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.actual_row8 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.actual_row9 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.actual_row10 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.actual_row11 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.actual_row12 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.actual_row13 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.actual_row14 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.actual_row15 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.actual_row16 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.actual_row17 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.actual_row18 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.actual_row19 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.actual_row20 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.actual_row21 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.actual_row22 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.actual_row23 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.actual_row24 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.actual_row25 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.actual_row26 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.actual_row27 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.actual_row28 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.actual_row29 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.actual_row30 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.actual_row31 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.actual_row32 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.actual_row33 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.actual_row34 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.actual_row35 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.actual_row36 c
 · exact RR1296D4B2AuditPLURadixOnlyPilot.actual_row37 c
 · exact RR1296D4B2AuditPLURadixOnlyOldRow.actual_row38 c
lemma actual_fact (r:Fin f)(c:Fin n):liftRaw (frozenRawMatrix radixLabel (perm r) c)=tailExp PL PU r.val c.val 0 f:=by
 have H:=all_factor r c
 rw [cachedMatrix_eq,fastSample_eq] at H
 exact H
theorem radix_full_first_scan :
 ∃R,FirstSourceScan (frozenRawMatrix radixLabel) R (pivotCols n hn Jn f) (doneCols n hn (RR1296D4B2AuditPLUPlanCertificate.nextCol Jn f)) ∧
 SourceScan (frozenRawMatrix radixLabel) R (pivotCols n hn Jn f) (doneCols n hn (RR1296D4B2AuditPLUPlanCertificate.nextCol Jn f)) :=
 actual_plu_source_scan radixLabel PL PU perm (oF f) _ _ only_plan hLower actual_fact
variable {K:Type*}[Field K][CharZero K]
theorem radix_actual_T (u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Fin 4→K):
 ∃R,FirstSourceScan (frozenRawMatrix radixLabel) R (pivotCols n hn Jn f) (doneCols n hn (RR1296D4B2AuditPLUPlanCertificate.nextCol Jn f)) ∧
 (∀c:Fin 24,GammaActualAllFixedNat.OldRows u i (tagOfLabel radixLabel)
   (AtlasD6SourceCell.generalAB (AtlasD6SourceCell.labelRank (tagOfLabel radixLabel)))
   (fun j=>GammaActualFixedBasis.fixedEval u i
    (AtlasD6SourceCell.generalBasis (AtlasD6SourceCell.labelRank (tagOfLabel radixLabel))
     (sourceLabelBasis radixLabel (sourceRawBasis splitCols R))) j c)) :=
 actual_plu_source_T_oldRows u i hu hi x y radixLabel PL PU perm (oF f) _ _ only_plan hLower actual_fact (by simp) splitCols split_actual_piv
#print axioms all_factor
#print axioms radix_full_first_scan
#print axioms radix_actual_T
end RR1296D4B2AuditPLURadixOnlyFinal

