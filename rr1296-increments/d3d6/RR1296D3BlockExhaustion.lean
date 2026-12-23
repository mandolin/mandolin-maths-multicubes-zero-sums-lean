import RR1296D3RowLength
namespace RR1296D3BlockExhaustion
open D3Isolated Matrix
open scoped BigOperators
variable {K : Type*} [Field K]
def fixedRowPred (b : RRLabel) (g h : Nat) : Prop :=
  ∃ j : Fin 9, g=j.val ∧ h<rrSelectedRows b j
def activeRowPred (g h : Nat) : Prop :=
  ∃ j : Fin 4, g=9+j.val ∧ h<rrVariableRows j
theorem descriptor_mem_iff (b : RRLabel) (g h : Nat) :
    (g,h) ∈ rrChartRows b ↔ fixedRowPred b g h ∨ activeRowPred g h := by
  unfold rrChartRows fixedRowPred activeRowPred
  simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range,List.mem_finRange,
    true_and,Prod.mk.injEq]
  constructor
  · rintro (⟨j,k,hk,rfl,rfl⟩|⟨j,k,hk,rfl,rfl⟩)
    · exact Or.inl ⟨j,rfl,hk⟩
    · exact Or.inr ⟨j,rfl,hk⟩
  · rintro (⟨j,rfl,hk⟩|⟨j,rfl,hk⟩)
    · exact Or.inl ⟨j,h,hk,rfl,rfl⟩
    · exact Or.inr ⟨j,h,hk,rfl,rfl⟩
theorem descriptor_of_row (b : RRLabel) (r : Fin (rrRowCount (rrN b))) :
    (rrChartRows b).getD r.val (0,0) ∈ rrChartRows b := by
  have hr : r.val < (rrChartRows b).length := by rw [RR1296D3RowLength.actual_rows_length]; exact r.isLt
  change ((rrChartRows b)[r.val]?).getD (0,0) ∈ rrChartRows b
  rw [List.getElem?_eq_getElem hr]
  exact List.getElem_mem hr
theorem all_chart_rows_by_thirteen_blocks (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) :
    (rrChartMatrix u i x y b).mulVec v=0 ↔
    (∀ g : Fin 9, ∀ h < rrSelectedRows b g,
      ∑ j, rrChartEntry u i x y (rrN b) (g.val,h)
        ((rrMonomials (rrN b)).getD j.val (0,0)) * v j = 0) ∧
    (∀ g : Fin 4, ∀ h < rrVariableRows g,
      ∑ j, rrChartEntry u i x y (rrN b) (9+g.val,h)
        ((rrMonomials (rrN b)).getD j.val (0,0)) * v j = 0) := by
  have row_of_mem (g h : Nat) (hm : (g,h) ∈ rrChartRows b) :
    ∃ r : Fin (rrRowCount (rrN b)), (rrChartRows b).getD r.val (0,0) = (g,h) := by
    rcases List.mem_iff_getElem.mp hm with ⟨q,hq,he⟩
    refine ⟨⟨q,by simpa only [RR1296D3RowLength.actual_rows_length b] using hq⟩,?_⟩
    change ((rrChartRows b)[q]?).getD (0,0) = (g,h)
    rw [List.getElem?_eq_getElem hq]
    exact he
  constructor
  · intro H
    constructor
    · intro g h hh
      obtain ⟨r,hr⟩ := row_of_mem g.val h ((descriptor_mem_iff b _ _).mpr (Or.inl ⟨g,rfl,hh⟩))
      have HH := congrFun H r
      simpa only [Matrix.mulVec,dotProduct,rrChartMatrix,hr,Pi.zero_apply] using HH
    · intro g h hh
      obtain ⟨r,hr⟩ := row_of_mem (9+g.val) h ((descriptor_mem_iff b _ _).mpr (Or.inr ⟨g,rfl,hh⟩))
      have HH := congrFun H r
      simpa only [Matrix.mulVec,dotProduct,rrChartMatrix,hr,Pi.zero_apply] using HH
  · rintro ⟨hf,hv⟩
    funext r
    have hm := descriptor_of_row b r
    generalize he : (rrChartRows b).getD r.val (0,0) = e at hm
    obtain ⟨g,h⟩ := e
    rcases (descriptor_mem_iff b g h).mp hm with ⟨q,hq,hh⟩|⟨q,hq,hh⟩
    · subst g
      simpa only [Matrix.mulVec,dotProduct,rrChartMatrix,he,Pi.zero_apply] using hf q h hh
    · subst g
      simpa only [Matrix.mulVec,dotProduct,rrChartMatrix,he,Pi.zero_apply] using hv q h hh
#print axioms descriptor_mem_iff
#print axioms descriptor_of_row
#print axioms all_chart_rows_by_thirteen_blocks
end RR1296D3BlockExhaustion