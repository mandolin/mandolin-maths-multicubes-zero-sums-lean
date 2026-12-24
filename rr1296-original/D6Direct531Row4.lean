import D6Direct531Data
namespace D6Direct531Proofs
open D6Direct531Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row4 (k:Nat)(hk:k<24):residual 4 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 4 0 r4 c0 r4_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 1 r4 c1 r4_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 2 r4 c2 r4_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 3 r4 c3 r4_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 4 r4 c4 r4_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 5 r4 c5 r4_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 6 r4 c6 r4_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 7 r4 c7 r4_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 8 r4 c8 r4_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 9 r4 c9 r4_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 10 r4 c10 r4_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 11 r4 c11 r4_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 12 r4 c12 r4_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 13 r4 c13 r4_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 14 r4 c14 r4_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 15 r4 c15 r4_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 16 r4 c16 r4_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 17 r4 c17 r4_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 18 r4 c18 r4_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 19 r4 c19 r4_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 20 r4 c20 r4_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 21 r4 c21 r4_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 22 r4 c22 r4_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 4 23 r4 c23 r4_exact c23_exact]
    decide +kernel
#print axioms row4
end D6Direct531Proofs
