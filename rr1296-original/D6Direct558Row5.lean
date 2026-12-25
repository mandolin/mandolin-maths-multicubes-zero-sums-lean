import D6Direct558Data
namespace D6Direct558Proofs
open D6Direct558Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row5 (k:Nat)(hk:k<24):residual 5 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 5 0 r5 c0 r5_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 1 r5 c1 r5_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 2 r5 c2 r5_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 3 r5 c3 r5_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 4 r5 c4 r5_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 5 r5 c5 r5_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 6 r5 c6 r5_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 7 r5 c7 r5_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 8 r5 c8 r5_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 9 r5 c9 r5_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 10 r5 c10 r5_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 11 r5 c11 r5_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 12 r5 c12 r5_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 13 r5 c13 r5_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 14 r5 c14 r5_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 15 r5 c15 r5_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 16 r5 c16 r5_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 17 r5 c17 r5_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 18 r5 c18 r5_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 19 r5 c19 r5_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 20 r5 c20 r5_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 21 r5 c21 r5_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 22 r5 c22 r5_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 5 23 r5 c23 r5_exact c23_exact]
    decide +kernel
#print axioms row5
end D6Direct558Proofs
