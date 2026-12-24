import D6Direct523
namespace D6Direct523Proofs
open D6Direct523 D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row9 (k:Nat)(hk:k<24):residual 9 k=zero6:=by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[0]?.getD [])) (D6Direct522Data.lookup j d0))=zero6
    rw [D6Direct522Slim.c0_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[1]?.getD [])) (D6Direct522Data.lookup j d1))=zero6
    rw [D6Direct522Slim.c1_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[2]?.getD [])) (D6Direct522Data.lookup j d2))=zero6
    rw [D6Direct522Slim.c2_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[3]?.getD [])) (D6Direct522Data.lookup j d3))=zero6
    rw [D6Direct522Slim.c3_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[4]?.getD [])) (D6Direct522Data.lookup j d4))=zero6
    rw [D6Direct522Slim.c4_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[5]?.getD [])) (D6Direct522Data.lookup j d5))=zero6
    rw [D6Direct522Slim.c5_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[6]?.getD [])) (D6Direct522Data.lookup j d6))=zero6
    rw [D6Direct522Slim.c6_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[7]?.getD [])) (D6Direct522Data.lookup j d7))=zero6
    rw [D6Direct522Slim.c7_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[8]?.getD [])) (D6Direct522Data.lookup j d8))=zero6
    rw [D6Direct522Slim.c8_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[9]?.getD [])) (D6Direct522Data.lookup j d9))=zero6
    rw [D6Direct522Slim.c9_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[10]?.getD [])) (D6Direct522Data.lookup j d10))=zero6
    rw [D6Direct522Slim.c10_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[11]?.getD [])) (D6Direct522Data.lookup j d11))=zero6
    rw [D6Direct522Slim.c11_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[12]?.getD [])) (D6Direct522Data.lookup j d12))=zero6
    rw [D6Direct522Slim.c12_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[13]?.getD [])) (D6Direct522Data.lookup j d13))=zero6
    rw [D6Direct522Slim.c13_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[14]?.getD [])) (D6Direct522Data.lookup j d14))=zero6
    rw [D6Direct522Slim.c14_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[15]?.getD [])) (D6Direct522Data.lookup j d15))=zero6
    rw [D6Direct522Slim.c15_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[16]?.getD [])) (D6Direct522Data.lookup j d16))=zero6
    rw [D6Direct522Slim.c16_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[17]?.getD [])) (D6Direct522Data.lookup j d17))=zero6
    rw [D6Direct522Slim.c17_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[18]?.getD [])) (D6Direct522Data.lookup j d18))=zero6
    rw [D6Direct522Slim.c18_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[19]?.getD [])) (D6Direct522Data.lookup j d19))=zero6
    rw [D6Direct522Slim.c19_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[20]?.getD [])) (D6Direct522Data.lookup j d20))=zero6
    rw [D6Direct522Slim.c20_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[21]?.getD [])) (D6Direct522Data.lookup j d21))=zero6
    rw [D6Direct522Slim.c21_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[22]?.getD [])) (D6Direct522Data.lookup j d22))=zero6
    rw [D6Direct522Slim.c22_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
  · rw [h]
    change rowDotRec addedRow weightAt (fun j=>add6 (D6Direct522Data.lookup j (D6Direct522Data.cols[23]?.getD [])) (D6Direct522Data.lookup j d23))=zero6
    rw [D6Direct522Slim.c23_exact,←D6Direct522Slim.sparseDot_exact]
    decide +kernel
#print axioms row9
end D6Direct523Proofs

