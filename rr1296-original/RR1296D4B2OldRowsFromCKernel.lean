import RR1296D4B2ActualFixedRowDescriptor
import RR1296D4B2GeneralABMonomialOrder
import RR1296D3ActualMonomialBasis
namespace RR1296D4B2OldRowsFromCKernel
open Matrix Multicubes GammaActualAllFixedNat AtlasD6SourceCell RR1296D3ActualMonomialBasis RR1296D3Bridge RR1296D4B2ActualGeneralLabelShape RR1296D4B2GeneralABMonomialOrder RR1296D4B2OldRowsPhysicalMatrix RR1296D4B2PhysicalFixedCEntry RR1296D4B2ActualFixedRowDescriptor
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1600000
def rankWidth (b:RRLabel):Nat:=(labelRank (tagOfLabel b)+4)+(labelRank (tagOfLabel b)+2)+labelRank (tagOfLabel b)
def cCol (b:RRLabel):Fin (rankWidth b)≃Fin (rrColumnCount (rrN b)):=finCongr (actual_general_label_monomial_count b)
lemma cCol_val (b:RRLabel)(j:Fin (rankWidth b)):(cCol b j).val=j.val:=rfl
lemma actual_AB_C_col (b:RRLabel)(j:Fin (rankWidth b)):
 (rrMonomials (rrN b)).getD (cCol b j).val (0,0)=generalAB (labelRank (tagOfLabel b)) j:=by
 have Hb:=actual_tag_n_bounds b
 have H1:1≤labelRank (tagOfLabel b):=by unfold labelRank;omega
 have H2:labelRank (tagOfLabel b)+3=rrN b:=by
  unfold labelRank
  rw [←actual_tag_n];omega
 rw [cCol_val,←H2]
 exact actual_generalAB_get _ H1 j
lemma oldrows_from_actual_C_fixed (u i:K)(xx yy:Fin 4→K)(b:RRLabel)(c:Fin (rankWidth b)→K)
 (hC:∀r:Fin (rrRowCount (rrN b)),((rrChartRows b).getD r.val (0,0)).1<9→
 ∑j:Fin (rankWidth b),rrChartMatrix u i xx yy b r (cCol b j)*
   (((2:K)^(generalAB (labelRank (tagOfLabel b)) j).1*32^(generalAB (labelRank (tagOfLabel b)) j).2)*c j)=0):
 OldRows u i (tagOfLabel b) (generalAB (labelRank (tagOfLabel b))) c:=by
 let T:=tagOfLabel b
 let ab:=generalAB (labelRank T)
 have H:=actual_tag_n_bounds b
 have hsmall:T.n≤23:=H.2
 have hpow (j:Fin (rankWidth b)):(ab j).2≤2:=by
  have HH:=pickedMonomial_admissible b (cCol b j)
  change ((rrMonomials (rrN b)).getD (cCol b j).val (0,0)).2<3 ∧ _ at HH
  rw [actual_AB_C_col b j] at HH
  exact Nat.lt_succ_iff.mp HH.1
 have horder (j:Fin (rankWidth b)):(ab j).1+2*(ab j).2≤T.n:=by
  have HH:=pickedMonomial_admissible b (cCol b j)
  have HH2:=HH.2
  change ((rrMonomials (rrN b)).getD (cCol b j).val (0,0)).1+2*((rrMonomials (rrN b)).getD (cCol b j).val (0,0)).2≤rrN b at HH2
  rw [actual_AB_C_col b j] at HH2
  exact HH2.trans_eq (actual_tag_n b).symm
 apply physicalFixed_kernel_rows u i T ab c hsmall (by change (b.2 0).val≤2;omega) (by change (b.2 1).val≤2;omega)
  (by change (b.2 2).val≤2;omega) (by change (b.2 3).val≤2;omega) hpow horder
 funext R
 obtain ⟨r,hr⟩:=actual_fixed_descriptor_index u b R
 have HH:=hC r (by rw [hr];exact descriptor_lt9 R)
 change (∑j,physicalFixed u i T ab R j*c j)=0
 apply Eq.trans _ HH
 apply Finset.sum_congr rfl
 intro j _
 rw [physicalFixed_C_entry u i T ab R j hsmall xx yy]
 unfold rrChartMatrix
 rw [hr,actual_AB_C_col b j,←actual_tag_n]
 ring
#print axioms oldrows_from_actual_C_fixed
end RR1296D4B2OldRowsFromCKernel


