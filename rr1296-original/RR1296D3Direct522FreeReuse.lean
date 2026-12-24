import D6Direct523Free
namespace RR1296D3Direct522FreeReuse
open D6DirectWeightedBasisCore
/-- 523 changed only the pivot rows of T, not any retained free row;
    use the old already audited filter, not a new numeric check. -/
theorem same_free_entry (j k:Nat)(hk:k<24):
    D6Direct523.colAt (18+j) k = D6Direct522Data.colAt (18+j) k := by
  have H:=D6Direct523Free.lookup_filter (D6Direct523.delta k) (18+j) (by omega)
  unfold D6Direct523.colAt D6Direct523.deltaAt
  rw [←H,D6Direct523Free.delta_free_filter k hk]
  change add6 (D6Direct522Data.colAt (18+j) k) zero6 = _
  exact add6_zero_right _
/-- Exact old 522 free block follows from existing true 523 free block
    and definitional equality of both source lc and monomial weights. -/
theorem free_block522 (j k:Nat)(hj:j<24)(hk:k<24):
    scale6 (D6Direct522Data.weightAt (18+j)) (D6Direct522Data.colAt (18+j) k)=
      if j=k then D6Direct523Free.scalar6 (D6Direct522Data.lc[k]?.getD 0) else zero6 := by
  have H:=D6Direct523Free.free_block j k hj hk
  change scale6 (D6Direct522Data.weightAt (18+j)) (D6Direct523.colAt (18+j) k)=
    (if j=k then D6Direct523Free.scalar6 (D6Direct522Data.lc[k]?.getD 0) else zero6) at H
  rw [same_free_entry j k hk] at H
  exact H
#print axioms same_free_entry
#print axioms free_block522
end RR1296D3Direct522FreeReuse
