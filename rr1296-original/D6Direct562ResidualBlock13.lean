import D6Direct562Data
namespace D6Direct562Proofs
open D6Direct562Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row26 (k:Nat)(hk:k<24):residual 26 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 26 0 r26 c0 r26_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 1 r26 c1 r26_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 2 r26 c2 r26_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 3 r26 c3 r26_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 4 r26 c4 r26_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 5 r26 c5 r26_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 6 r26 c6 r26_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 7 r26 c7 r26_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 8 r26 c8 r26_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 9 r26 c9 r26_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 10 r26 c10 r26_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 11 r26 c11 r26_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 12 r26 c12 r26_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 13 r26 c13 r26_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 14 r26 c14 r26_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 15 r26 c15 r26_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 16 r26 c16 r26_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 17 r26 c17 r26_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 18 r26 c18 r26_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 19 r26 c19 r26_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 20 r26 c20 r26_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 21 r26 c21 r26_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 22 r26 c22 r26_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 26 23 r26 c23 r26_exact c23_exact]
    decide +kernel
#print axioms row26
theorem row27 (k:Nat)(hk:k<24):residual 27 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 27 0 r27 c0 r27_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 1 r27 c1 r27_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 2 r27 c2 r27_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 3 r27 c3 r27_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 4 r27 c4 r27_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 5 r27 c5 r27_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 6 r27 c6 r27_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 7 r27 c7 r27_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 8 r27 c8 r27_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 9 r27 c9 r27_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 10 r27 c10 r27_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 11 r27 c11 r27_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 12 r27 c12 r27_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 13 r27 c13 r27_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 14 r27 c14 r27_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 15 r27 c15 r27_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 16 r27 c16 r27_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 17 r27 c17 r27_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 18 r27 c18 r27_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 19 r27 c19 r27_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 20 r27 c20 r27_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 21 r27 c21 r27_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 22 r27 c22 r27_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 27 23 r27 c23 r27_exact c23_exact]
    decide +kernel
#print axioms row27

end D6Direct562Proofs
