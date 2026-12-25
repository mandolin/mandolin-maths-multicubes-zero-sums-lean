import D6Direct558Data
namespace D6Direct558Proofs
open D6Direct558Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row22 (k:Nat)(hk:k<24):residual 22 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 22 0 r22 c0 r22_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 1 r22 c1 r22_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 2 r22 c2 r22_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 3 r22 c3 r22_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 4 r22 c4 r22_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 5 r22 c5 r22_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 6 r22 c6 r22_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 7 r22 c7 r22_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 8 r22 c8 r22_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 9 r22 c9 r22_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 10 r22 c10 r22_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 11 r22 c11 r22_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 12 r22 c12 r22_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 13 r22 c13 r22_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 14 r22 c14 r22_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 15 r22 c15 r22_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 16 r22 c16 r22_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 17 r22 c17 r22_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 18 r22 c18 r22_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 19 r22 c19 r22_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 20 r22 c20 r22_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 21 r22 c21 r22_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 22 r22 c22 r22_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 22 23 r22 c23 r22_exact c23_exact]
    decide +kernel
#print axioms row22
end D6Direct558Proofs
