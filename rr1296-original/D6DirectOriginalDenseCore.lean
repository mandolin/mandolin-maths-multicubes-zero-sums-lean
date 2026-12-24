import RR1296D3DenseCancellation
namespace D6DirectOriginalDenseCore
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3SparseDenseLookup
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def supportOK (n:Nat)(row:Sparse):Prop :=
 (keys row).Nodup ∧ (keys row).all (fun j=>decide (j<n))=true
instance (n:Nat)(row:Sparse):Decidable (supportOK n row):=by unfold supportOK;infer_instance
theorem support_inside (n:Nat)(row:Sparse)(h:supportOK n row):
 ∀j∈keys row,j∈List.range n:=by
 intro j hj
 have H:=List.all_eq_true.mp h.2 j hj
 exact List.mem_range.mpr (of_decide_eq_true H)
theorem lookup_filtered_map (js:List Nat)(F:Nat→Six Int)(j:Nat)(hn:js.Nodup):
 D6Direct522Data.lookup j ((js.map (fun k=>(k,F k))).filter (fun z=>!decide (z.2=(zero6:Six Int)))) =
 if j∈js then F j else zero6:=by
 induction js with
 | nil=>simp [D6Direct522Data.lookup]
 | cons x xs ih=>
   have hs:=List.nodup_cons.mp hn
   by_cases hz:F x=zero6
   · by_cases hj:j=x
     · subst j
       simp [List.filter,hz,D6Direct522Data.lookup,ih hs.2,hs.1]
     · simp [List.filter,hz,D6Direct522Data.lookup,ih hs.2,List.mem_cons,hj]
   · by_cases hj:j=x
     · subst j
       simp [List.filter,hz,D6Direct522Data.lookup]
     · simp [List.filter,hz,D6Direct522Data.lookup,ih hs.2,List.mem_cons,hj]
#print axioms support_inside
#print axioms lookup_filtered_map
end D6DirectOriginalDenseCore

