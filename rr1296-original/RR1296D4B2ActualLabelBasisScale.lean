import RR1296D4B2ActualSourcePhysicalBasis
import RR1296D4B2GeneralBasisCColumns
namespace RR1296D4B2ActualLabelBasisScale
open Matrix Multicubes GammaActualKxLane GammaActualAllFixedNat GammaActualFixedBasis AtlasD6SourceCell RR1296D4B2ActualGeneralLabelShape RR1296D4B2OldRowsFromCKernel RR1296D4B2GeneralIntegralBasisScale RR1296D4B2GeneralBasisCColumns RR1296D4B2ActualSourcePhysicalBasis RR1296D4B2ActualLCMScale RR1296D4B2MasterRawSixEval
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1200000
def sourceLabelBasis (b:RRLabel)(B:Fin (rankWidth b)→Fin 24→Raw):LabelBasis (labelRank (tagOfLabel b)):=
 sourceT_int B (WNat (generalAB (labelRank (tagOfLabel b))))
lemma actual_source_label_scale (u i:K)(b:RRLabel)(B:Fin (rankWidth b)→Fin 24→Raw)(j:Fin (rankWidth b))(k:Fin 24):
 fixedEval u i (generalBasis (labelRank (tagOfLabel b)) (sourceLabelBasis b B)) j k=
 emb u i (B j k)*(sourceLCM B (WNat (generalAB (labelRank (tagOfLabel b)))) k:K)/sourceW (generalAB (labelRank (tagOfLabel b))) j:=by
 calc
  _ = emb u i (fun h=>(sourceT_int B (WNat (generalAB (labelRank (tagOfLabel b)))) j k h:ℚ)):=by
   change GammaActualKxLane.value u i (fun h:Fin 6=>(sourceT_int B (WNat (generalAB (labelRank (tagOfLabel b)))) j k h:K))=_
   simp only [emb,Rat.cast_intCast]
  _ = _ := sourceT_scaled_field u i B (generalAB (labelRank (tagOfLabel b))) j k
theorem actual_source_label_oldRows (u i:K)(xx yy:Fin 4→K)(b:RRLabel)(B:Fin (rankWidth b)→Fin 24→Raw)
 (hC:∀r:Fin (rrRowCount (rrN b)),((rrChartRows b).getD r.val (0,0)).1<9→∀k:Fin 24,
 ∑j:Fin (rankWidth b),rrChartMatrix u i xx yy b r (cCol b j)*emb u i (B j k)=0):
 ∀k:Fin 24,OldRows u i (tagOfLabel b) (generalAB (labelRank (tagOfLabel b)))
  (fun j=>fixedEval u i (generalBasis (labelRank (tagOfLabel b)) (sourceLabelBasis b B)) j k):=by
 exact actual_C_basis_columns_OldRows u i xx yy b _ (fun j k=>emb u i (B j k))
   (fun k=>(sourceLCM B (WNat (generalAB (labelRank (tagOfLabel b)))) k:K)) hC (actual_source_label_scale u i b B)
#print axioms actual_source_label_scale
#print axioms actual_source_label_oldRows
end RR1296D4B2ActualLabelBasisScale



