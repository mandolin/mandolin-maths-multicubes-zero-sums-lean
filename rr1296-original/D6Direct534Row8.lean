import D6Direct534Data
namespace D6Direct534Proofs
open D6Direct534Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row8 (k:Nat)(hk:k<24):residual 8 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 8 0 r8 c0 r8_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 1 r8 c1 r8_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 2 r8 c2 r8_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 3 r8 c3 r8_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 4 r8 c4 r8_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 5 r8 c5 r8_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 6 r8 c6 r8_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 7 r8 c7 r8_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 8 r8 c8 r8_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 9 r8 c9 r8_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 10 r8 c10 r8_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 11 r8 c11 r8_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 12 r8 c12 r8_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 13 r8 c13 r8_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 14 r8 c14 r8_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 15 r8 c15 r8_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 16 r8 c16 r8_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 17 r8 c17 r8_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 18 r8 c18 r8_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 19 r8 c19 r8_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 20 r8 c20 r8_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 21 r8 c21 r8_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 22 r8 c22 r8_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 8 23 r8 c23 r8_exact c23_exact]
    decide +kernel
#print axioms row8
end D6Direct534Proofs
