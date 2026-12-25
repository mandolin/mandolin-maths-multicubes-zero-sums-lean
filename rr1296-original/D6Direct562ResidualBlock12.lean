import D6Direct562Data
namespace D6Direct562Proofs
open D6Direct562Data D6DirectWeightedBasisCore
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
theorem row25 (k:Nat)(hk:k<24):residual 25 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 25 0 r25 c0 r25_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 1 r25 c1 r25_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 2 r25 c2 r25_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 3 r25 c3 r25_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 4 r25 c4 r25_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 5 r25 c5 r25_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 6 r25 c6 r25_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 7 r25 c7 r25_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 8 r25 c8 r25_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 9 r25 c9 r25_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 10 r25 c10 r25_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 11 r25 c11 r25_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 12 r25 c12 r25_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 13 r25 c13 r25_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 14 r25 c14 r25_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 15 r25 c15 r25_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 16 r25 c16 r25_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 17 r25 c17 r25_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 18 r25 c18 r25_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 19 r25 c19 r25_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 20 r25 c20 r25_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 21 r25 c21 r25_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 22 r25 c22 r25_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 25 23 r25 c23 r25_exact c23_exact]
    decide +kernel
#print axioms row25

end D6Direct562Proofs
