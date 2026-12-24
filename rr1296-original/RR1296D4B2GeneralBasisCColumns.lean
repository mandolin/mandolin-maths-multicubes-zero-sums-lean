import RR1296D4B2OldRowsFromCKernel
import RR1296D4B2GeneralIntegralBasisScale
namespace RR1296D4B2GeneralBasisCColumns
open Matrix Multicubes GammaActualAllFixedNat GammaActualFixedBasis AtlasD6SourceCell RR1296D4B2ActualGeneralLabelShape RR1296D4B2OldRowsFromCKernel RR1296D4B2GeneralIntegralBasisScale
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1200000
lemma actual_C_basis_columns_OldRows (u i:K)(xx yy:Fin 4→K)(b:RRLabel)(T:LabelBasis (labelRank (tagOfLabel b)))
 (B0:Matrix (Fin (rankWidth b)) (Fin 24) K)(cs:Fin 24→K)
 (hC:∀r:Fin (rrRowCount (rrN b)),((rrChartRows b).getD r.val (0,0)).1<9→∀k:Fin 24,
 ∑j:Fin (rankWidth b),rrChartMatrix u i xx yy b r (cCol b j)*B0 j k=0)
 (hscale:∀j k,fixedEval u i (generalBasis (labelRank (tagOfLabel b)) T) j k=
    B0 j k*cs k/sourceW (generalAB (labelRank (tagOfLabel b))) j):
 ∀k:Fin 24,OldRows u i (tagOfLabel b) (generalAB (labelRank (tagOfLabel b)))
  (fun j=>fixedEval u i (generalBasis (labelRank (tagOfLabel b)) T) j k):=by
 intro k
 apply oldrows_from_actual_C_fixed u i xx yy b
 intro r hr
 calc
  _ =∑ j:Fin (rankWidth b),rrChartMatrix u i xx yy b r (cCol b j)*B0 j k*cs k:=by
   apply Finset.sum_congr rfl
   intro j _
   have HS:=hscale j k
   rw [HS]
   let m:=generalAB (labelRank (tagOfLabel b))
   have hw:sourceW m j≠(0:K):=sourceW_nonzero _ (by norm_num) j
   change rrChartMatrix u i xx yy b r (cCol b j)*(sourceW m j*(B0 j k*cs k/sourceW m j))=_
   field_simp [hw]
  _ = (∑ j:Fin (rankWidth b),rrChartMatrix u i xx yy b r (cCol b j)*B0 j k)*cs k:=(Finset.sum_mul ..).symm
  _ =0:=by rw [hC r hr k,zero_mul]
#print axioms actual_C_basis_columns_OldRows
end RR1296D4B2GeneralBasisCColumns

