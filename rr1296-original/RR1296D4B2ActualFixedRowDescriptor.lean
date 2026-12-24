import RR1296D4B2PhysicalFixedCEntry
import RR1296D4B2ActualGeneralLabelShape
import RR1296D3RowLength
namespace RR1296D4B2ActualFixedRowDescriptor
open Multicubes GammaActualAllFixedNat GammaActualQuarticChartFixed GammaActualQuarticDMonic RR1296D4B2OldRowsPhysicalMatrix RR1296D4B2PhysicalFixedCEntry RR1296D4B2ActualGeneralLabelShape
variable {K:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1200000
lemma desc_selected (u:K)(b:RRLabel)(r:FixedRow u (tagOfLabel b)):
 (descriptor r).2<rrSelectedRows b ⟨(descriptor r).1,descriptor_lt9 r⟩:=by
 cases r with
 | g1 hh k=>
   have h:(b.1 0).val=1:=by simpa [tagOfLabel] using hh
   simpa [descriptor,rrSelectedRows,rrFixedSteps,h] using k.isLt
 | g2 hh k=>
   have h:(b.1 1).val=1:=by simpa [tagOfLabel] using hh
   simpa [descriptor,rrSelectedRows,rrFixedSteps,h] using k.isLt
 | g3 hh t k=>
   have h:(b.1 2).val=1:=by simpa [tagOfLabel] using hh
   simp [descriptor,rrSelectedRows,rrFixedSteps,h]
   omega
 | g4 hh t k=>
   have h:(b.1 3).val=1:=by simpa [tagOfLabel] using hh
   simp [descriptor,rrSelectedRows,rrFixedSteps,h]
   omega
 | g5 k=>simpa [descriptor,rrSelectedRows,rrFixedSteps,tagOfLabel] using k.isLt
 | g6a k=>
   have hk:k.val<(b.2 1).val:=k.isLt
   simp [descriptor,rrSelectedRows,rrFixedSteps]
   omega
 | g6b k=>
   have hk:k.val<(b.2 1).val:=k.isLt
   simp [descriptor,rrSelectedRows,rrFixedSteps]
   omega
 | g7v hh k=>
   have hh':1≤(b.2 2).val:=hh
   have HD:(oldD (masterQuarticD u false)).natDegree=4:=(actual_old_quartics_monic u false).2
   have hk:k.val<4:=by simpa only [HD] using k.isLt
   simp [descriptor,rrSelectedRows,rrFixedSteps];omega
 | g7t hh k=>
   have hh':2≤(b.2 2).val:=hh
   have HD:(oldD (masterQuarticD u false)).natDegree=4:=(actual_old_quartics_monic u false).2
   have hk:k.val<4:=by simpa only [HD] using k.isLt
   simp [descriptor,rrSelectedRows,rrFixedSteps];omega
 | g8v hh k=>
   have hh':1≤(b.2 3).val:=hh
   have HD:(oldD (masterQuarticD u true)).natDegree=4:=(actual_old_quartics_monic u true).2
   have hk:k.val<4:=by simpa only [HD] using k.isLt
   simp [descriptor,rrSelectedRows,rrFixedSteps];omega
 | g8t hh k=>
   have hh':2≤(b.2 3).val:=hh
   have HD:(oldD (masterQuarticD u true)).natDegree=4:=(actual_old_quartics_monic u true).2
   have hk:k.val<4:=by simpa only [HD] using k.isLt
   simp [descriptor,rrSelectedRows,rrFixedSteps];omega
 | g9 k=>simpa [descriptor,rrSelectedRows,actual_tag_l] using k.isLt
lemma actual_fixed_descriptor_mem (u:K)(b:RRLabel)(r:FixedRow u (tagOfLabel b)):
 descriptor r∈rrChartRows b:=by
 apply List.mem_append.mpr
 left
 apply List.mem_flatMap.mpr
 refine ⟨⟨(descriptor r).1,descriptor_lt9 r⟩,List.mem_finRange _,?_⟩
 apply List.mem_map.mpr
 exact ⟨(descriptor r).2,List.mem_range.mpr (desc_selected u b r),Prod.ext rfl rfl⟩
lemma actual_fixed_descriptor_index (u:K)(b:RRLabel)(r:FixedRow u (tagOfLabel b)):
 ∃j:Fin (rrRowCount (rrN b)),(rrChartRows b).getD j.val (0,0)=descriptor r:=by
 obtain ⟨j,hj,h⟩:=List.mem_iff_getElem.mp (actual_fixed_descriptor_mem u b r)
 refine ⟨⟨j,by rwa [RR1296D3RowLength.actual_rows_length] at hj⟩,?_⟩
 change ((rrChartRows b)[j]?).getD (0,0)=descriptor r
 rw [List.getElem?_eq_getElem hj]
 exact h
#print axioms desc_selected
#print axioms actual_fixed_descriptor_index
end RR1296D4B2ActualFixedRowDescriptor


