import D6Direct523
import D6DirectListSum
namespace RR1296D3SparseDenseLookup
open D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
variable {K:Type}[Lean.Grind.CommRing K]
abbrev Sparse := List (Nat × Six Int)
abbrev keys (row:Sparse):List Nat := row.map Prod.fst

theorem lookup_absent (row:Sparse)(j:Nat)(h:j∉keys row):
 D6Direct522Data.lookup j row=zero6 := by
 induction row with
 | nil=>rfl
 | cons a as ih=>
   rcases a with ⟨k,x⟩
   have hh:j≠k ∧ j∉keys as:=by simpa [keys] using h
   simp [D6Direct522Data.lookup,hh.1,ih hh.2]

theorem sumR_map_add (js:List Nat)(f g:Nat→K):
 sumR (js.map (fun j=>f j+g j))=sumR (js.map f)+sumR (js.map g) := by
 induction js with
 | nil=>simp only [List.map_nil,sumR];grind
 | cons a as ih=>simp only [List.map_cons,sumR,ih];grind

theorem sumR_spike (js:List Nat)(a:Nat)(v:K)(hn:js.Nodup):
 sumR (js.map (fun j=>if j=a then v else 0)) = if a∈js then v else 0 := by
 induction js with
 | nil=>simp [sumR]
 | cons b bs ih=>
   have h:=List.nodup_cons.mp hn
   simp only [List.map_cons,sumR,ih h.2]
   by_cases H:b=a
   · subst b
     have he:a∉bs:=h.1
     simp [he];grind
   · have HH:a≠b:=Ne.symm H
     simp [H,HH];grind

/-- For distinct keys inside the dense enumeration, sparse lookup sum
    equals dense sum. No assumptions on coeff operation except zero. -/
theorem lookup_sum_dense (row:Sparse)(js:List Nat)(f:Nat→Six Int→K)
 (h0:∀ j,f j zero6=0)(hj:js.Nodup)(hr:(keys row).Nodup)
 (hinside:∀ j∈keys row,j∈js):
 sumR (js.map (fun j=>f j (D6Direct522Data.lookup j row))) =
 sumR (row.map (fun z=>f z.1 z.2)) := by
 induction row with
 | nil=>
   simp only [D6Direct522Data.lookup,h0,List.map_nil,sumR]
   induction js with
   | nil=>rfl
   | cons a as ih=>simp [sumR,ih] <;> grind
 | cons x xs ih=>
   rcases x with ⟨a,v⟩
   have hkey:(a::keys xs).Nodup:=by simpa [keys] using hr
   have ha:a∉keys xs:=(List.nodup_cons.mp hkey).1
   have hxs:(keys xs).Nodup:=(List.nodup_cons.mp hkey).2
   have hai:a∈js:=hinside a (by simp [keys])
   have hxi:∀ j∈keys xs,j∈js:=by intro j hh;apply hinside j;simp [keys,hh]
   have H: (fun j=>f j (D6Direct522Data.lookup j ((a,v)::xs))) =
       (fun j=>f j (D6Direct522Data.lookup j xs)+(if j=a then f a v else 0)) := by
     funext j
     by_cases H:j=a
     · subst j
       simp [D6Direct522Data.lookup,lookup_absent xs a ha,h0];grind
     · simp [D6Direct522Data.lookup,H];grind
   rw [H,sumR_map_add,ih hxs hxi,sumR_spike js a (f a v) hj,if_pos hai]
   simp only [List.map_cons,sumR]
   grind

theorem scalarRow_entry_sum (row:Sparse)(e:Emb Int K)(W:Nat→K)
 (T:Nat→Six K)(u i:K):
 scalarRow (row.map (fun z=>(z.1,map6 e z.2))) W T u i=
 sumR (row.map (fun z=>eval6 u i (map6 e z.2)*W z.1*eval6 u i (T z.1))) := by
 induction row with
 | nil=>rfl
 | cons x xs ih=>simp only [List.map_cons,scalarRow,sumR,ih]

theorem scalarRow_lookup_dense (row:Sparse)(js:List Nat)(e:Emb Int K)
 (W:Nat→K)(T:Nat→Six K)(u i:K)(hj:js.Nodup)(hr:(keys row).Nodup)
 (hinside:∀ j∈keys row,j∈js):
 scalarRow (row.map (fun z=>(z.1,map6 e z.2))) W T u i=
 sumR (js.map (fun j=>eval6 u i (map6 e (D6Direct522Data.lookup j row))*W j*eval6 u i (T j))) := by
 rw [scalarRow_entry_sum]
 symm
 apply lookup_sum_dense row js (fun j z=>eval6 u i (map6 e z)*W j*eval6 u i (T j)) _ hj hr hinside
 intro j
 rw [map6_zero,eval6_zero]
 grind
#print axioms lookup_absent
#print axioms sumR_map_add
#print axioms sumR_spike
#print axioms lookup_sum_dense
#print axioms scalarRow_entry_sum
#print axioms scalarRow_lookup_dense
end RR1296D3SparseDenseLookup
