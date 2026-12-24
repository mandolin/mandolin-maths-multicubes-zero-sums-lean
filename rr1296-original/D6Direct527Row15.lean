import D6Direct527Data
namespace D6Direct527Proofs
open D6Direct527Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row15 (k:Nat)(hk:k<24):residual 15 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 15 0 r15 c0 r15_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 1 r15 c1 r15_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 2 r15 c2 r15_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 3 r15 c3 r15_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 4 r15 c4 r15_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 5 r15 c5 r15_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 6 r15 c6 r15_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 7 r15 c7 r15_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 8 r15 c8 r15_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 9 r15 c9 r15_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 10 r15 c10 r15_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 11 r15 c11 r15_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 12 r15 c12 r15_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 13 r15 c13 r15_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 14 r15 c14 r15_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 15 r15 c15 r15_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 16 r15 c16 r15_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 17 r15 c17 r15_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 18 r15 c18 r15_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 19 r15 c19 r15_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 20 r15 c20 r15_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 21 r15 c21 r15_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 22 r15 c22 r15_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 15 23 r15 c23 r15_exact c23_exact]
    decide +kernel
#print axioms row15
end D6Direct527Proofs
