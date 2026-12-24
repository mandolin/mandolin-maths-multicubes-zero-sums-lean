import RR1296D4B2AuditPLUHighProduct0
import RR1296D4B2AuditPLUHighProduct1
import RR1296D4B2AuditPLUHighProduct2
import RR1296D4B2AuditPLUHighProduct3
import RR1296D4B2AuditPLUHighProduct4
import RR1296D4B2AuditPLUHighProduct5
import RR1296D4B2AuditPLUHighPilot
import RR1296D4B2AuditPLUHighShape
import RR1296D4B2AuditPLUHighSplit
namespace RR1296D4B2AuditPLUHighFinal
open RR1296D4B2AuditPLUHighData RR1296D4B2AuditPLUHighShape RR1296D4B2AuditPLUHighSplit RR1296D4B2AuditPLUTail RR1296D4B2AuditPLUTailTruncate RR1296D4B2AuditMasterCache RR1296D4B2AuditComputableMatrix RR1296D4B2AuditSourceLift RR1296D4B2ActualLabelFrozenRawMatrix RR1296D4B2AuditPLUActualSource RR1296D4B2AuditPLUTrace RR1296D4B2AuditPLUPlanIndices RR1296D4B2ActualRawSourceScan RR1296D4B2ActualLabelBasisScale RR1296D4B2ActualGeneralLabelShape
set_option maxHeartbeats 1500000
lemma all_factor (r:Fin f)(c:Fin n):cachedMatrix highLabel (pF r) c=tailExp Lf Uf r.val c.val 0 f:=by
 rw [tailExp_truncate Lf Uf f r.val c.val r.isLt hLower]
 fin_cases r
 · exact RR1296D4B2AuditPLUHighPilot.row0_exact c
 · exact RR1296D4B2AuditPLUHighProduct0.row1_exact c
 · exact RR1296D4B2AuditPLUHighProduct0.row2_exact c
 · exact RR1296D4B2AuditPLUHighProduct0.row3_exact c
 · exact RR1296D4B2AuditPLUHighProduct0.row4_exact c
 · exact RR1296D4B2AuditPLUHighProduct0.row5_exact c
 · exact RR1296D4B2AuditPLUHighProduct0.row6_exact c
 · exact RR1296D4B2AuditPLUHighProduct1.row7_exact c
 · exact RR1296D4B2AuditPLUHighProduct1.row8_exact c
 · exact RR1296D4B2AuditPLUHighProduct1.row9_exact c
 · exact RR1296D4B2AuditPLUHighProduct1.row10_exact c
 · exact RR1296D4B2AuditPLUHighProduct1.row11_exact c
 · exact RR1296D4B2AuditPLUHighProduct1.row12_exact c
 · exact RR1296D4B2AuditPLUHighProduct1.row13_exact c
 · exact RR1296D4B2AuditPLUHighProduct2.row14_exact c
 · exact RR1296D4B2AuditPLUHighProduct2.row15_exact c
 · exact RR1296D4B2AuditPLUHighProduct2.row16_exact c
 · exact RR1296D4B2AuditPLUHighProduct2.row17_exact c
 · exact RR1296D4B2AuditPLUHighProduct2.row18_exact c
 · exact RR1296D4B2AuditPLUHighProduct2.row19_exact c
 · exact RR1296D4B2AuditPLUHighProduct2.row20_exact c
 · exact RR1296D4B2AuditPLUHighProduct3.row21_exact c
 · exact RR1296D4B2AuditPLUHighProduct3.row22_exact c
 · exact RR1296D4B2AuditPLUHighProduct3.row23_exact c
 · exact RR1296D4B2AuditPLUHighProduct3.row24_exact c
 · exact RR1296D4B2AuditPLUHighProduct3.row25_exact c
 · exact RR1296D4B2AuditPLUHighProduct3.row26_exact c
 · exact RR1296D4B2AuditPLUHighProduct3.row27_exact c
 · exact RR1296D4B2AuditPLUHighProduct4.row28_exact c
 · exact RR1296D4B2AuditPLUHighProduct4.row29_exact c
 · exact RR1296D4B2AuditPLUHighProduct4.row30_exact c
 · exact RR1296D4B2AuditPLUHighProduct4.row31_exact c
 · exact RR1296D4B2AuditPLUHighProduct4.row32_exact c
 · exact RR1296D4B2AuditPLUHighProduct4.row33_exact c
 · exact RR1296D4B2AuditPLUHighProduct4.row34_exact c
 · exact RR1296D4B2AuditPLUHighProduct5.row35_exact c
 · exact RR1296D4B2AuditPLUHighProduct5.row36_exact c
 · exact RR1296D4B2AuditPLUHighProduct5.row37_exact c
 · exact RR1296D4B2AuditPLUHighProduct5.row38_exact c
 · exact RR1296D4B2AuditPLUHighProduct5.row39_exact c
 · exact RR1296D4B2AuditPLUHighProduct5.row40_exact c
 · exact RR1296D4B2AuditPLUHighProduct5.row41_exact c
lemma actual_fact (r:Fin f)(c:Fin n):liftRaw (frozenRawMatrix highLabel (perm r) c)=tailExp Lf Uf r.val c.val 0 f:=by
 have H:=all_factor r c
 rw [cachedMatrix_eq,fastSample_eq] at H
 exact H
theorem high_full_first_scan :
 ∃R,FirstSourceScan (frozenRawMatrix highLabel) R (pivotCols n hn Jn f) (doneCols n hn (RR1296D4B2AuditPLUPlanCertificate.nextCol Jn f)) ∧
 SourceScan (frozenRawMatrix highLabel) R (pivotCols n hn Jn f) (doneCols n hn (RR1296D4B2AuditPLUPlanCertificate.nextCol Jn f)) :=
 actual_plu_source_scan highLabel Lf Uf perm (oF f) _ _ high_plan hLower actual_fact
variable {K:Type*}[Field K][CharZero K]
theorem high_actual_T (u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Fin 4→K):
 ∃R,FirstSourceScan (frozenRawMatrix highLabel) R (pivotCols n hn Jn f) (doneCols n hn (RR1296D4B2AuditPLUPlanCertificate.nextCol Jn f)) ∧
 (∀c:Fin 24,GammaActualAllFixedNat.OldRows u i (tagOfLabel highLabel)
   (AtlasD6SourceCell.generalAB (AtlasD6SourceCell.labelRank (tagOfLabel highLabel)))
   (fun j=>GammaActualFixedBasis.fixedEval u i
    (AtlasD6SourceCell.generalBasis (AtlasD6SourceCell.labelRank (tagOfLabel highLabel))
     (sourceLabelBasis highLabel (sourceRawBasis splitCols R))) j c)) :=
 actual_plu_source_T_oldRows u i hu hi x y highLabel Lf Uf perm (oF f) _ _ high_plan hLower actual_fact (by simp) splitCols split_actual_piv
#print axioms all_factor
#print axioms high_full_first_scan
#print axioms high_actual_T
end RR1296D4B2AuditPLUHighFinal

