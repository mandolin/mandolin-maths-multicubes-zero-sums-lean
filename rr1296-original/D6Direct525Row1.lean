import D6Direct525Data
namespace D6Direct525Proofs
open D6Direct525Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row1 (k:Nat)(hk:k<24):residual 1 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 1 0 r1 c0 r1_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 1 r1 c1 r1_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 2 r1 c2 r1_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 3 r1 c3 r1_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 4 r1 c4 r1_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 5 r1 c5 r1_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 6 r1 c6 r1_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 7 r1 c7 r1_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 8 r1 c8 r1_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 9 r1 c9 r1_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 10 r1 c10 r1_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 11 r1 c11 r1_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 12 r1 c12 r1_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 13 r1 c13 r1_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 14 r1 c14 r1_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 15 r1 c15 r1_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 16 r1 c16 r1_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 17 r1 c17 r1_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 18 r1 c18 r1_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 19 r1 c19 r1_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 20 r1 c20 r1_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 21 r1 c21 r1_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 22 r1 c22 r1_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 1 23 r1 c23 r1_exact c23_exact]
    decide +kernel
#print axioms row1
end D6Direct525Proofs
