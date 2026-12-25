import D6Direct566Data
namespace D6Direct566Proofs
open D6Direct566Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row6 (k:Nat)(hk:k<24):residual 6 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 6 0 r6 c0 r6_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 1 r6 c1 r6_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 2 r6 c2 r6_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 3 r6 c3 r6_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 4 r6 c4 r6_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 5 r6 c5 r6_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 6 r6 c6 r6_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 7 r6 c7 r6_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 8 r6 c8 r6_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 9 r6 c9 r6_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 10 r6 c10 r6_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 11 r6 c11 r6_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 12 r6 c12 r6_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 13 r6 c13 r6_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 14 r6 c14 r6_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 15 r6 c15 r6_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 16 r6 c16 r6_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 17 r6 c17 r6_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 18 r6 c18 r6_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 19 r6 c19 r6_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 20 r6 c20 r6_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 21 r6 c21 r6_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 22 r6 c22 r6_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 6 23 r6 c23 r6_exact c23_exact]
    decide +kernel
#print axioms row6
theorem row7 (k:Nat)(hk:k<24):residual 7 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 7 0 r7 c0 r7_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 1 r7 c1 r7_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 2 r7 c2 r7_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 3 r7 c3 r7_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 4 r7 c4 r7_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 5 r7 c5 r7_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 6 r7 c6 r7_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 7 r7 c7 r7_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 8 r7 c8 r7_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 9 r7 c9 r7_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 10 r7 c10 r7_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 11 r7 c11 r7_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 12 r7 c12 r7_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 13 r7 c13 r7_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 14 r7 c14 r7_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 15 r7 c15 r7_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 16 r7 c16 r7_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 17 r7 c17 r7_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 18 r7 c18 r7_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 19 r7 c19 r7_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 20 r7 c20 r7_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 21 r7 c21 r7_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 22 r7 c22 r7_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 7 23 r7 c23 r7_exact c23_exact]
    decide +kernel
#print axioms row7

end D6Direct566Proofs
