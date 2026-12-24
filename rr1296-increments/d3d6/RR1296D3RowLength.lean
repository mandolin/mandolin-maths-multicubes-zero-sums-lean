import RR1296D3WorkingJet

open D3Isolated
namespace RR1296D3RowLength

theorem actual_rows_length (b : RRLabel) :
    (rrChartRows b).length = rrRowCount (rrN b) := by
  have hb : 9 + rrWeight b ≤ 3 * rrH b := by
    unfold rrH
    omega
  have hh : rrWeight b + rrL b + 18 = rrRowCount (rrN b) := by
    unfold rrL rrRowCount rrN Multicubes.rrN
    unfold rrH at hb ⊢
    change 9 + Multicubes.rrWeight b ≤ 3 * ((11 + Multicubes.rrWeight b) / 3) at hb
    change Multicubes.rrWeight b + (3 * ((11 + Multicubes.rrWeight b) / 3) - (9 + Multicubes.rrWeight b)) + 18 = 3 * (6 + (11 + Multicubes.rrWeight b) / 3) - 9
    omega
  rw [← hh]
  simp [rrChartRows, List.finRange_succ, List.flatMap_map, rrSelectedRows, rrFixedSteps, rrVariableRows,
    rrWeight, Multicubes.rrWeight, Fin.sum_univ_succ] <;> omega

#print axioms actual_rows_length
end RR1296D3RowLength



