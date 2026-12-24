import D6Direct536Data
namespace D6Direct536Proofs
open D6Direct536Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row13 (k:Nat)(hk:k<24):residual 13 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 13 0 r13 c0 r13_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 1 r13 c1 r13_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 2 r13 c2 r13_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 3 r13 c3 r13_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 4 r13 c4 r13_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 5 r13 c5 r13_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 6 r13 c6 r13_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 7 r13 c7 r13_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 8 r13 c8 r13_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 9 r13 c9 r13_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 10 r13 c10 r13_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 11 r13 c11 r13_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 12 r13 c12 r13_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 13 r13 c13 r13_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 14 r13 c14 r13_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 15 r13 c15 r13_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 16 r13 c16 r13_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 17 r13 c17 r13_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 18 r13 c18 r13_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 19 r13 c19 r13_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 20 r13 c20 r13_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 21 r13 c21 r13_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 22 r13 c22 r13_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 13 23 r13 c23 r13_exact c23_exact]
    decide +kernel
#print axioms row13
end D6Direct536Proofs
