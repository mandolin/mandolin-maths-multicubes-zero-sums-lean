import D6Direct536Data
namespace D6Direct536Proofs
open D6Direct536Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row24 (k:Nat)(hk:k<24):residual 24 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 24 0 r24 c0 r24_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 1 r24 c1 r24_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 2 r24 c2 r24_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 3 r24 c3 r24_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 4 r24 c4 r24_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 5 r24 c5 r24_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 6 r24 c6 r24_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 7 r24 c7 r24_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 8 r24 c8 r24_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 9 r24 c9 r24_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 10 r24 c10 r24_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 11 r24 c11 r24_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 12 r24 c12 r24_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 13 r24 c13 r24_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 14 r24 c14 r24_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 15 r24 c15 r24_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 16 r24 c16 r24_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 17 r24 c17 r24_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 18 r24 c18 r24_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 19 r24 c19 r24_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 20 r24 c20 r24_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 21 r24 c21 r24_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 22 r24 c22 r24_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 24 23 r24 c23 r24_exact c23_exact]
    decide +kernel
#print axioms row24
end D6Direct536Proofs
