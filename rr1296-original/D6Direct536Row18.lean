import D6Direct536Data
namespace D6Direct536Proofs
open D6Direct536Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row18 (k:Nat)(hk:k<24):residual 18 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 18 0 r18 c0 r18_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 1 r18 c1 r18_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 2 r18 c2 r18_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 3 r18 c3 r18_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 4 r18 c4 r18_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 5 r18 c5 r18_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 6 r18 c6 r18_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 7 r18 c7 r18_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 8 r18 c8 r18_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 9 r18 c9 r18_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 10 r18 c10 r18_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 11 r18 c11 r18_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 12 r18 c12 r18_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 13 r18 c13 r18_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 14 r18 c14 r18_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 15 r18 c15 r18_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 16 r18 c16 r18_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 17 r18 c17 r18_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 18 r18 c18 r18_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 19 r18 c19 r18_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 20 r18 c20 r18_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 21 r18 c21 r18_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 22 r18 c22 r18_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 18 23 r18 c23 r18_exact c23_exact]
    decide +kernel
#print axioms row18
end D6Direct536Proofs
