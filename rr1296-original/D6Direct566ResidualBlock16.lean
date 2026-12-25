import D6Direct566Data
namespace D6Direct566Proofs
open D6Direct566Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row32 (k:Nat)(hk:k<24):residual 32 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 32 0 r32 c0 r32_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 1 r32 c1 r32_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 2 r32 c2 r32_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 3 r32 c3 r32_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 4 r32 c4 r32_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 5 r32 c5 r32_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 6 r32 c6 r32_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 7 r32 c7 r32_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 8 r32 c8 r32_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 9 r32 c9 r32_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 10 r32 c10 r32_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 11 r32 c11 r32_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 12 r32 c12 r32_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 13 r32 c13 r32_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 14 r32 c14 r32_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 15 r32 c15 r32_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 16 r32 c16 r32_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 17 r32 c17 r32_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 18 r32 c18 r32_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 19 r32 c19 r32_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 20 r32 c20 r32_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 21 r32 c21 r32_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 22 r32 c22 r32_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 32 23 r32 c23 r32_exact c23_exact]
    decide +kernel
#print axioms row32

end D6Direct566Proofs
