import D6Direct558Data
namespace D6Direct558Free
open D6Direct558Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def scalar6 (a:Int):Six Int:=⟨⟨a,0,0⟩,zero3⟩
def freeIndex (k:Nat):Nat:=if k=0 then 26 else 27+k
def freeValue (k:Nat):Int:=(#[106874033640,1781233894,13456411,179767615235958255,13456411,179767615235958255,13456411,59922538411986085,13456411,215302576,383504245836710944,53825644,479380307295888680,26912822,179767615235958255,13456411,179767615235958255,13456411,179767615235958255,13456411,179767615235958255,13456411,35953523047191651,13456411]:Array Int)[k]?.getD 0
theorem lookup_filter (row:List (Nat×Six Int))(j:Nat)(hj:j=26∨28≤j):
 D6Direct522Data.lookup j (row.filter (fun z=>decide (z.1=26∨28≤z.1)))=D6Direct522Data.lookup j row:=by
 induction row with
 | nil=>rfl
 | cons x xs ih=>
   cases x with
   | mk t v=>
     simp at ih
     by_cases ht:t=26∨28≤t
     · simp [List.filter,ht,D6Direct522Data.lookup,ih]
     · have h:j≠t:=by omega
       simp [List.filter,ht,D6Direct522Data.lookup,h,ih]
theorem actual_free_filter (k:Nat)(hk:k<24):
 (cols[k]?.getD []).filter (fun z=>decide (z.1=26∨28≤z.1))=[(freeIndex k,scalar6 (freeValue k))]:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,c0_exact];decide +kernel
 · rw [h,c1_exact];decide +kernel
 · rw [h,c2_exact];decide +kernel
 · rw [h,c3_exact];decide +kernel
 · rw [h,c4_exact];decide +kernel
 · rw [h,c5_exact];decide +kernel
 · rw [h,c6_exact];decide +kernel
 · rw [h,c7_exact];decide +kernel
 · rw [h,c8_exact];decide +kernel
 · rw [h,c9_exact];decide +kernel
 · rw [h,c10_exact];decide +kernel
 · rw [h,c11_exact];decide +kernel
 · rw [h,c12_exact];decide +kernel
 · rw [h,c13_exact];decide +kernel
 · rw [h,c14_exact];decide +kernel
 · rw [h,c15_exact];decide +kernel
 · rw [h,c16_exact];decide +kernel
 · rw [h,c17_exact];decide +kernel
 · rw [h,c18_exact];decide +kernel
 · rw [h,c19_exact];decide +kernel
 · rw [h,c20_exact];decide +kernel
 · rw [h,c21_exact];decide +kernel
 · rw [h,c22_exact];decide +kernel
 · rw [h,c23_exact];decide +kernel
theorem scale_value (k:Nat)(hk:k<24):weightAt (freeIndex k)*freeValue k=lc[k]?.getD 0:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
theorem free_block (j k:Nat)(hj:j<24)(hk:k<24):
 scale6 (weightAt (freeIndex j)) (colAt (freeIndex j) k)=if j=k then scalar6 (lc[k]?.getD 0) else zero6:=by
 have H:=lookup_filter (cols[k]?.getD []) (freeIndex j) (by unfold freeIndex;split <;> omega)
 unfold colAt
 rw [←H,actual_free_filter k hk]
 simp only [D6Direct522Data.lookup]
 by_cases h:j=k
 · subst j
   simp only [if_pos rfl]
   unfold scalar6 scale6 scale3 zero3
   dsimp
   rw [scale_value k hk]
   congr 1 <;> congr 1 <;> omega
 · have h':freeIndex j≠freeIndex k:=by unfold freeIndex;split <;> (try split) <;> omega
   simp [h,h',D6Direct522Slim.scale_zero]
#print axioms lookup_filter
#print axioms actual_free_filter
#print axioms scale_value
#print axioms free_block
end D6Direct558Free
