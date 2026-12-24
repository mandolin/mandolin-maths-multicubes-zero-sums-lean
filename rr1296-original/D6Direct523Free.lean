import D6Direct523
namespace D6Direct523Free
open D6Direct523 D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def scalar6 (a:Int):Six Int:=⟨⟨a,0,0⟩,zero3⟩
def freeValue (k:Nat):Int:=(#[14321600,98811879200,3580400,24702969800,447550,3087871225,223775,3087871225,223775,3087871225,223775,3087871225,1790200,12351484900,447550,3087871225,223775,3087871225,223775,3087871225,44755,617574245,223775,3087871225]:Array Int)[k]?.getD 0
theorem lookup_filter (row:List (Nat×Six Int))(j:Nat)(hj:18≤j):
 D6Direct522Data.lookup j (row.filter (fun z=>decide (18≤z.1)))=D6Direct522Data.lookup j row:=by
 induction row with
 | nil=>rfl
 | cons x xs ih=>
   cases x with
   | mk t v=>
     by_cases ht:18≤t
     · simp [List.filter,ht,D6Direct522Data.lookup,ih]
     · have h:j≠t:=by omega
       simp [List.filter,ht,D6Direct522Data.lookup,h,ih]
theorem old_free_filter (k:Nat)(hk:k<24):
 (D6Direct522Data.cols[k]?.getD []).filter (fun z=>decide (18≤z.1))=[(18+k,scalar6 (freeValue k))]:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,D6Direct522Slim.c0_exact];decide +kernel
 · rw [h,D6Direct522Slim.c1_exact];decide +kernel
 · rw [h,D6Direct522Slim.c2_exact];decide +kernel
 · rw [h,D6Direct522Slim.c3_exact];decide +kernel
 · rw [h,D6Direct522Slim.c4_exact];decide +kernel
 · rw [h,D6Direct522Slim.c5_exact];decide +kernel
 · rw [h,D6Direct522Slim.c6_exact];decide +kernel
 · rw [h,D6Direct522Slim.c7_exact];decide +kernel
 · rw [h,D6Direct522Slim.c8_exact];decide +kernel
 · rw [h,D6Direct522Slim.c9_exact];decide +kernel
 · rw [h,D6Direct522Slim.c10_exact];decide +kernel
 · rw [h,D6Direct522Slim.c11_exact];decide +kernel
 · rw [h,D6Direct522Slim.c12_exact];decide +kernel
 · rw [h,D6Direct522Slim.c13_exact];decide +kernel
 · rw [h,D6Direct522Slim.c14_exact];decide +kernel
 · rw [h,D6Direct522Slim.c15_exact];decide +kernel
 · rw [h,D6Direct522Slim.c16_exact];decide +kernel
 · rw [h,D6Direct522Slim.c17_exact];decide +kernel
 · rw [h,D6Direct522Slim.c18_exact];decide +kernel
 · rw [h,D6Direct522Slim.c19_exact];decide +kernel
 · rw [h,D6Direct522Slim.c20_exact];decide +kernel
 · rw [h,D6Direct522Slim.c21_exact];decide +kernel
 · rw [h,D6Direct522Slim.c22_exact];decide +kernel
 · rw [h,D6Direct522Slim.c23_exact];decide +kernel
theorem delta_free_filter (k:Nat)(hk:k<24):
 (delta k).filter (fun z=>decide (18≤z.1))=[]:=by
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
theorem scale_value (k:Nat)(hk:k<24):weightAt (18+k)*freeValue k=lc[k]?.getD 0:=by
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
 scale6 (weightAt (18+j)) (colAt (18+j) k)=if j=k then scalar6 (lc[k]?.getD 0) else zero6:=by
 have H:=lookup_filter (D6Direct522Data.cols[k]?.getD []) (18+j) (by omega)
 have D:=lookup_filter (delta k) (18+j) (by omega)
 unfold colAt deltaAt D6Direct522Data.colAt
 rw [←H,←D,old_free_filter k hk,delta_free_filter k hk]
 simp only [D6Direct522Data.lookup,add6_zero_right]
 by_cases h:j=k
 · subst j
   simp only [if_pos rfl]
   unfold scalar6 scale6 scale3 zero3
   dsimp
   rw [scale_value k hk]
   congr 1 <;> congr 1 <;> omega
 · have h':18+j≠18+k:=by omega
   simp [h,h',D6Direct522Slim.scale_zero]
#print axioms lookup_filter
#print axioms old_free_filter
#print axioms delta_free_filter
#print axioms scale_value
#print axioms free_block
end D6Direct523Free

