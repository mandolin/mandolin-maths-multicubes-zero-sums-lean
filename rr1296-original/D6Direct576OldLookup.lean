import RR1296Direct522SourceAll
namespace D6Direct576OldLookup
open D6DirectWeightedBasisCore
set_option maxRecDepth 30000
theorem lookup_filtered_indexed (xs:List Nat)(f:Nat→Six Int)(j:Nat)(hn:xs.Nodup):
 D6Direct522Data.lookup j ((xs.map (fun t=>(t,f t))).filter (fun z=>!decide (z.2=(zero6:Six Int))))=if j∈xs then f j else zero6:=by
 induction xs with
 | nil=>simp [D6Direct522Data.lookup]
 | cons t ts ih=>
   have ht:=List.nodup_cons.mp hn
   have E:=ih ht.2
   by_cases h:j=t
   · subst j
     by_cases hf:f t=zero6
     · simp [hf,ht.1,E]
     · simp [hf,D6Direct522Data.lookup]
   · by_cases hf:f t=zero6
     · simp [hf,h,E]
     · simp [hf,h,D6Direct522Data.lookup,E]
theorem old_lookup (r j:Nat)(hr:r<18)(hj:j<42):
 D6Direct522Data.rowAt r j=RR1296Direct522SourceShape.sourceRow r j:=by
 unfold D6Direct522Data.rowAt
 rw [←RR1296Direct522SourceAll.actual_source_sparse r hr]
 unfold RR1296Direct522SparseBridge.sparseRow RR1296Direct522SparseBridge.denseRow
 rw [lookup_filtered_indexed _ _ _ List.nodup_range,if_pos (List.mem_range.mpr hj)]
#print axioms lookup_filtered_indexed
#print axioms old_lookup
end D6Direct576OldLookup
