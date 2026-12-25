import D6Direct566Data
namespace D6Direct566Proofs
open D6Direct566Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row30 (k:Nat)(hk:k<24):residual 30 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 30 0 r30 c0 r30_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 1 r30 c1 r30_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 2 r30 c2 r30_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 3 r30 c3 r30_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 4 r30 c4 r30_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 5 r30 c5 r30_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 6 r30 c6 r30_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 7 r30 c7 r30_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 8 r30 c8 r30_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 9 r30 c9 r30_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 10 r30 c10 r30_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 11 r30 c11 r30_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 12 r30 c12 r30_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 13 r30 c13 r30_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 14 r30 c14 r30_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 15 r30 c15 r30_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 16 r30 c16 r30_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 17 r30 c17 r30_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 18 r30 c18 r30_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 19 r30 c19 r30_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 20 r30 c20 r30_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 21 r30 c21 r30_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 22 r30 c22 r30_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 30 23 r30 c23 r30_exact c23_exact]
    decide +kernel
#print axioms row30
theorem row31 (k:Nat)(hk:k<24):residual 31 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 31 0 r31 c0 r31_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 1 r31 c1 r31_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 2 r31 c2 r31_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 3 r31 c3 r31_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 4 r31 c4 r31_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 5 r31 c5 r31_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 6 r31 c6 r31_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 7 r31 c7 r31_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 8 r31 c8 r31_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 9 r31 c9 r31_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 10 r31 c10 r31_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 11 r31 c11 r31_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 12 r31 c12 r31_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 13 r31 c13 r31_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 14 r31 c14 r31_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 15 r31 c15 r31_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 16 r31 c16 r31_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 17 r31 c17 r31_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 18 r31 c18 r31_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 19 r31 c19 r31_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 20 r31 c20 r31_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 21 r31 c21 r31_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 22 r31 c22 r31_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 31 23 r31 c23 r31_exact c23_exact]
    decide +kernel
#print axioms row31

end D6Direct566Proofs
