import D6Direct529Data
namespace D6Direct529Proofs
open D6Direct529Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row2 (k:Nat)(hk:k<24):residual 2 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 2 0 r2 c0 r2_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 1 r2 c1 r2_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 2 r2 c2 r2_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 3 r2 c3 r2_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 4 r2 c4 r2_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 5 r2 c5 r2_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 6 r2 c6 r2_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 7 r2 c7 r2_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 8 r2 c8 r2_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 9 r2 c9 r2_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 10 r2 c10 r2_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 11 r2 c11 r2_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 12 r2 c12 r2_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 13 r2 c13 r2_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 14 r2 c14 r2_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 15 r2 c15 r2_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 16 r2 c16 r2_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 17 r2 c17 r2_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 18 r2 c18 r2_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 19 r2 c19 r2_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 20 r2 c20 r2_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 21 r2 c21 r2_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 22 r2 c22 r2_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 2 23 r2 c23 r2_exact c23_exact]
    decide +kernel
#print axioms row2
end D6Direct529Proofs
