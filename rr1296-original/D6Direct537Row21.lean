import D6Direct537Data
namespace D6Direct537Proofs
open D6Direct537Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row21 (k:Nat)(hk:k<24):residual 21 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 21 0 r21 c0 r21_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 1 r21 c1 r21_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 2 r21 c2 r21_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 3 r21 c3 r21_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 4 r21 c4 r21_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 5 r21 c5 r21_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 6 r21 c6 r21_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 7 r21 c7 r21_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 8 r21 c8 r21_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 9 r21 c9 r21_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 10 r21 c10 r21_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 11 r21 c11 r21_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 12 r21 c12 r21_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 13 r21 c13 r21_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 14 r21 c14 r21_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 15 r21 c15 r21_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 16 r21 c16 r21_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 17 r21 c17 r21_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 18 r21 c18 r21_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 19 r21 c19 r21_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 20 r21 c20 r21_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 21 r21 c21 r21_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 22 r21 c22 r21_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 21 23 r21 c23 r21_exact c23_exact]
    decide +kernel
#print axioms row21
end D6Direct537Proofs
