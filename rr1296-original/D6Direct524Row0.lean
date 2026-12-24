import D6Direct524Data
namespace D6Direct524Proofs
open D6Direct524Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row0 (k:Nat)(hk:k<24):residual 0 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 0 0 r0 c0 r0_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 1 r0 c1 r0_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 2 r0 c2 r0_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 3 r0 c3 r0_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 4 r0 c4 r0_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 5 r0 c5 r0_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 6 r0 c6 r0_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 7 r0 c7 r0_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 8 r0 c8 r0_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 9 r0 c9 r0_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 10 r0 c10 r0_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 11 r0 c11 r0_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 12 r0 c12 r0_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 13 r0 c13 r0_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 14 r0 c14 r0_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 15 r0 c15 r0_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 16 r0 c16 r0_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 17 r0 c17 r0_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 18 r0 c18 r0_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 19 r0 c19 r0_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 20 r0 c20 r0_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 21 r0 c21 r0_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 22 r0 c22 r0_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 0 23 r0 c23 r0_exact c23_exact]
    decide +kernel
#print axioms row0
end D6Direct524Proofs

