import D6Direct562Data
namespace D6Direct562Proofs
open D6Direct562Data D6DirectWeightedBasisCore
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
theorem row23 (k:Nat)(hk:k<24):residual 23 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 23 0 r23 c0 r23_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 1 r23 c1 r23_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 2 r23 c2 r23_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 3 r23 c3 r23_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 4 r23 c4 r23_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 5 r23 c5 r23_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 6 r23 c6 r23_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 7 r23 c7 r23_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 8 r23 c8 r23_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 9 r23 c9 r23_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 10 r23 c10 r23_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 11 r23 c11 r23_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 12 r23 c12 r23_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 13 r23 c13 r23_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 14 r23 c14 r23_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 15 r23 c15 r23_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 16 r23 c16 r23_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 17 r23 c17 r23_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 18 r23 c18 r23_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 19 r23 c19 r23_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 20 r23 c20 r23_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 21 r23 c21 r23_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 22 r23 c22 r23_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 23 23 r23 c23 r23_exact c23_exact]
    decide +kernel
#print axioms row23

end D6Direct562Proofs
