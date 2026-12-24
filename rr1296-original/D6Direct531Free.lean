import D6Direct531Data
namespace D6Direct531Free
open D6Direct531Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def scalar6 (a:Int):Six Int:=⟨⟨a,0,0⟩,zero3⟩
def freeValue (k:Nat):Int:=(#[169903371630799280,84951685815399640,42475842907699820,21237921453849910,10618960726924955,10618960726924955,10618960726924955,10618960726924955,10618960726924955,10618960726924955,10618960726924955,169903371630799280,42475842907699820,42475842907699820,21237921453849910,2123792145384991,2123792145384991,10618960726924955,10618960726924955,10618960726924955,10618960726924955,10618960726924955,10618960726924955,2123792145384991]:Array Int)[k]?.getD 0
theorem lookup_filter (row:List (Nat×Six Int))(j:Nat)(hj:21≤j):
 D6Direct522Data.lookup j (row.filter (fun z=>decide (21≤z.1)))=D6Direct522Data.lookup j row:=by
 induction row with
 | nil=>rfl
 | cons x xs ih=>
   cases x with
   | mk t v=>
     by_cases ht:21≤t
     · simp [List.filter,ht,D6Direct522Data.lookup,ih]
     · have h:j≠t:=by omega
       simp [List.filter,ht,D6Direct522Data.lookup,h,ih]
theorem actual_free_filter (k:Nat)(hk:k<24):
 (cols[k]?.getD []).filter (fun z=>decide (21≤z.1))=[(21+k,scalar6 (freeValue k))]:=by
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
theorem scale_value (k:Nat)(hk:k<24):weightAt (21+k)*freeValue k=lc[k]?.getD 0:=by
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
 scale6 (weightAt (21+j)) (colAt (21+j) k)=if j=k then scalar6 (lc[k]?.getD 0) else zero6:=by
 have H:=lookup_filter (cols[k]?.getD []) (21+j) (by omega)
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
 · have h':21+j≠21+k:=by omega
   simp [h,h',D6Direct522Slim.scale_zero]
#print axioms lookup_filter
#print axioms actual_free_filter
#print axioms scale_value
#print axioms free_block
end D6Direct531Free
