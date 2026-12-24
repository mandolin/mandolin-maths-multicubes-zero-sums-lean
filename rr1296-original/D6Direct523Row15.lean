import D6Direct523
namespace D6Direct523Proofs
open D6Direct523 D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem delta15 (k:Nat)(hk:k<24):rowDotRec (D6Direct522Data.rows[oldIndex 15]?.getD []) weightAt (fun j=>deltaAt j k)=zero6:=by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d0)=zero6
    rw [D6Direct522Slim.r14_exact]
    change rowDotRec D6Direct522Slim.r14 weightAt (fun _=>zero6)=zero6
    exact row_zero _ _
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d1)=zero6
    rw [D6Direct522Slim.r14_exact]
    rw [←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d2)=zero6
    rw [D6Direct522Slim.r14_exact]
    change rowDotRec D6Direct522Slim.r14 weightAt (fun _=>zero6)=zero6
    exact row_zero _ _
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d3)=zero6
    rw [D6Direct522Slim.r14_exact]
    rw [←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d4)=zero6
    rw [D6Direct522Slim.r14_exact]
    change rowDotRec D6Direct522Slim.r14 weightAt (fun _=>zero6)=zero6
    exact row_zero _ _
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d5)=zero6
    rw [D6Direct522Slim.r14_exact]
    rw [←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d6)=zero6
    rw [D6Direct522Slim.r14_exact]
    change rowDotRec D6Direct522Slim.r14 weightAt (fun _=>zero6)=zero6
    exact row_zero _ _
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d7)=zero6
    rw [D6Direct522Slim.r14_exact]
    rw [←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d8)=zero6
    rw [D6Direct522Slim.r14_exact]
    change rowDotRec D6Direct522Slim.r14 weightAt (fun _=>zero6)=zero6
    exact row_zero _ _
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d9)=zero6
    rw [D6Direct522Slim.r14_exact]
    rw [←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d10)=zero6
    rw [D6Direct522Slim.r14_exact]
    change rowDotRec D6Direct522Slim.r14 weightAt (fun _=>zero6)=zero6
    exact row_zero _ _
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d11)=zero6
    rw [D6Direct522Slim.r14_exact]
    rw [←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d12)=zero6
    rw [D6Direct522Slim.r14_exact]
    change rowDotRec D6Direct522Slim.r14 weightAt (fun _=>zero6)=zero6
    exact row_zero _ _
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d13)=zero6
    rw [D6Direct522Slim.r14_exact]
    rw [←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d14)=zero6
    rw [D6Direct522Slim.r14_exact]
    change rowDotRec D6Direct522Slim.r14 weightAt (fun _=>zero6)=zero6
    exact row_zero _ _
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d15)=zero6
    rw [D6Direct522Slim.r14_exact]
    rw [←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d16)=zero6
    rw [D6Direct522Slim.r14_exact]
    change rowDotRec D6Direct522Slim.r14 weightAt (fun _=>zero6)=zero6
    exact row_zero _ _
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d17)=zero6
    rw [D6Direct522Slim.r14_exact]
    rw [←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d18)=zero6
    rw [D6Direct522Slim.r14_exact]
    change rowDotRec D6Direct522Slim.r14 weightAt (fun _=>zero6)=zero6
    exact row_zero _ _
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d19)=zero6
    rw [D6Direct522Slim.r14_exact]
    rw [←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d20)=zero6
    rw [D6Direct522Slim.r14_exact]
    change rowDotRec D6Direct522Slim.r14 weightAt (fun _=>zero6)=zero6
    exact row_zero _ _
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d21)=zero6
    rw [D6Direct522Slim.r14_exact]
    rw [←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d22)=zero6
    rw [D6Direct522Slim.r14_exact]
    change rowDotRec D6Direct522Slim.r14 weightAt (fun _=>zero6)=zero6
    exact row_zero _ _
  · rw [h]
    change rowDotRec (D6Direct522Data.rows[14]?.getD []) weightAt (fun j=>D6Direct522Data.lookup j d23)=zero6
    rw [D6Direct522Slim.r14_exact]
    rw [←D6Direct522Slim.sparseDot_exact]
    decide +kernel
theorem row15 (k:Nat)(hk:k<24):residual 15 k=zero6:=common_row 15 k (by decide) (by decide) hk (delta15 k hk)
#print axioms delta15
#print axioms row15
end D6Direct523Proofs

