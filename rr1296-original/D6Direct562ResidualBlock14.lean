import D6Direct562Data
namespace D6Direct562Proofs
open D6Direct562Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row28 (k:Nat)(hk:k<24):residual 28 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 28 0 r28 c0 r28_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 1 r28 c1 r28_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 2 r28 c2 r28_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 3 r28 c3 r28_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 4 r28 c4 r28_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 5 r28 c5 r28_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 6 r28 c6 r28_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 7 r28 c7 r28_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 8 r28 c8 r28_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 9 r28 c9 r28_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 10 r28 c10 r28_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 11 r28 c11 r28_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 12 r28 c12 r28_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 13 r28 c13 r28_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 14 r28 c14 r28_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 15 r28 c15 r28_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 16 r28 c16 r28_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 17 r28 c17 r28_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 18 r28 c18 r28_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 19 r28 c19 r28_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 20 r28 c20 r28_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 21 r28 c21 r28_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 22 r28 c22 r28_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 28 23 r28 c23 r28_exact c23_exact]
    decide +kernel
#print axioms row28
theorem row29 (k:Nat)(hk:k<24):residual 29 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 29 0 r29 c0 r29_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 1 r29 c1 r29_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 2 r29 c2 r29_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 3 r29 c3 r29_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 4 r29 c4 r29_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 5 r29 c5 r29_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 6 r29 c6 r29_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 7 r29 c7 r29_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 8 r29 c8 r29_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 9 r29 c9 r29_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 10 r29 c10 r29_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 11 r29 c11 r29_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 12 r29 c12 r29_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 13 r29 c13 r29_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 14 r29 c14 r29_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 15 r29 c15 r29_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 16 r29 c16 r29_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 17 r29 c17 r29_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 18 r29 c18 r29_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 19 r29 c19 r29_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 20 r29 c20 r29_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 21 r29 c21 r29_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 22 r29 c22 r29_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 29 23 r29 c23 r29_exact c23_exact]
    decide +kernel
#print axioms row29

end D6Direct562Proofs
