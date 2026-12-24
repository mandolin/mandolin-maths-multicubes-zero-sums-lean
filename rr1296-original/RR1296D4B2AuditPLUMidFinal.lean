import RR1296D4B2AuditPLUMidProductPilot
import RR1296D4B2AuditPLUMidDirectPilot
import RR1296D4B2AuditPLUMidProduct0
import RR1296D4B2AuditPLUMidProduct1
import RR1296D4B2AuditPLUMidProduct2
import RR1296D4B2AuditPLUMidProduct3
import RR1296D4B2AuditPLUMidShape
import RR1296D4B2AuditPLUMidSplit
namespace RR1296D4B2AuditPLUMidFinal
open RR1296D4B2AuditPLUMidData RR1296D4B2AuditPLUMidShape RR1296D4B2AuditPLUMidSplit RR1296D4B2AuditPLUTail RR1296D4B2AuditPLUTailTruncate RR1296D4B2AuditMasterCache RR1296D4B2AuditComputableMatrix RR1296D4B2AuditSourceLift RR1296D4B2ActualLabelFrozenRawMatrix RR1296D4B2AuditPLUActualSource RR1296D4B2AuditPLUTrace RR1296D4B2AuditPLUPlanIndices RR1296D4B2ActualRawSourceScan RR1296D4B2ActualLabelBasisScale RR1296D4B2ActualGeneralLabelShape
set_option maxHeartbeats 1500000
lemma all_factor (r:Fin f)(c:Fin n):cachedMatrix midLabel (pF r) c=tailExp Lf Uf r.val c.val 0 f:=by
 rw [tailExp_truncate Lf Uf f r.val c.val r.isLt hLower]
 fin_cases r
 · exact RR1296D4B2AuditPLUMidProductPilot.row0_exact c
 · exact RR1296D4B2AuditPLUMidProduct0.row1_exact c
 · exact RR1296D4B2AuditPLUMidProduct0.row2_exact c
 · exact RR1296D4B2AuditPLUMidProduct0.row3_exact c
 · exact RR1296D4B2AuditPLUMidProduct0.row4_exact c
 · exact RR1296D4B2AuditPLUMidProduct0.row5_exact c
 · exact RR1296D4B2AuditPLUMidProduct0.row6_exact c
 · exact RR1296D4B2AuditPLUMidProduct0.row7_exact c
 · exact RR1296D4B2AuditPLUMidProduct0.row8_exact c
 · exact RR1296D4B2AuditPLUMidProduct0.row9_exact c
 · exact RR1296D4B2AuditPLUMidProduct1.row10_exact c
 · exact RR1296D4B2AuditPLUMidProduct1.row11_exact c
 · exact RR1296D4B2AuditPLUMidProduct1.row12_exact c
 · exact RR1296D4B2AuditPLUMidProduct1.row13_exact c
 · exact RR1296D4B2AuditPLUMidProduct1.row14_exact c
 · exact RR1296D4B2AuditPLUMidProduct1.row15_exact c
 · exact RR1296D4B2AuditPLUMidProduct1.row16_exact c
 · exact RR1296D4B2AuditPLUMidProduct1.row17_exact c
 · exact RR1296D4B2AuditPLUMidProduct1.row18_exact c
 · exact RR1296D4B2AuditPLUMidProduct2.row19_exact c
 · exact RR1296D4B2AuditPLUMidProduct2.row20_exact c
 · exact RR1296D4B2AuditPLUMidProduct2.row21_exact c
 · exact RR1296D4B2AuditPLUMidProduct2.row22_exact c
 · exact RR1296D4B2AuditPLUMidProduct2.row23_exact c
 · exact RR1296D4B2AuditPLUMidProduct2.row24_exact c
 · exact RR1296D4B2AuditPLUMidProduct2.row25_exact c
 · exact RR1296D4B2AuditPLUMidProduct2.row26_exact c
 · exact RR1296D4B2AuditPLUMidProduct2.row27_exact c
 · exact RR1296D4B2AuditPLUMidProduct3.row28_exact c
 · exact RR1296D4B2AuditPLUMidProduct3.row29_exact c
 · exact RR1296D4B2AuditPLUMidProduct3.row30_exact c
 · exact RR1296D4B2AuditPLUMidProduct3.row31_exact c
 · exact RR1296D4B2AuditPLUMidProduct3.row32_exact c
 · exact RR1296D4B2AuditPLUMidProduct3.row33_exact c
 · exact RR1296D4B2AuditPLUMidProduct3.row34_exact c
 · exact RR1296D4B2AuditPLUMidProduct3.row35_exact c
 · exact RR1296D4B2AuditPLUMidProduct3.row36_exact c
 · exact RR1296D4B2AuditPLUMidDirectPilot.row37_exact c
 · exact RR1296D4B2AuditPLUMidProductPilot.row38_exact c
lemma actual_fact (r:Fin f)(c:Fin n):liftRaw (frozenRawMatrix midLabel (perm r) c)=tailExp Lf Uf r.val c.val 0 f:=by
 have H:=all_factor r c
 rw [cachedMatrix_eq,fastSample_eq] at H
 exact H
theorem mid_full_first_scan :
 ∃R,FirstSourceScan (frozenRawMatrix midLabel) R (pivotCols n hn Jn f) (doneCols n hn (RR1296D4B2AuditPLUPlanCertificate.nextCol Jn f)) ∧
 SourceScan (frozenRawMatrix midLabel) R (pivotCols n hn Jn f) (doneCols n hn (RR1296D4B2AuditPLUPlanCertificate.nextCol Jn f)) :=
 actual_plu_source_scan midLabel Lf Uf perm (oF f) _ _ mid_plan hLower actual_fact
variable {K:Type*}[Field K][CharZero K]
theorem mid_actual_T (u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Fin 4→K):
 ∃R,FirstSourceScan (frozenRawMatrix midLabel) R (pivotCols n hn Jn f) (doneCols n hn (RR1296D4B2AuditPLUPlanCertificate.nextCol Jn f)) ∧
 (∀c:Fin 24,GammaActualAllFixedNat.OldRows u i (tagOfLabel midLabel)
   (AtlasD6SourceCell.generalAB (AtlasD6SourceCell.labelRank (tagOfLabel midLabel)))
   (fun j=>GammaActualFixedBasis.fixedEval u i
    (AtlasD6SourceCell.generalBasis (AtlasD6SourceCell.labelRank (tagOfLabel midLabel))
     (sourceLabelBasis midLabel (sourceRawBasis splitCols R))) j c)) :=
 actual_plu_source_T_oldRows u i hu hi x y midLabel Lf Uf perm (oF f) _ _ mid_plan hLower actual_fact (by simp) splitCols split_actual_piv
#print axioms all_factor
#print axioms mid_full_first_scan
#print axioms mid_actual_T
end RR1296D4B2AuditPLUMidFinal

