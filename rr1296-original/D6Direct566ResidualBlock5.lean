import D6Direct566Data
namespace D6Direct566Proofs
open D6Direct566Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row10 (k:Nat)(hk:k<24):residual 10 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 10 0 r10 c0 r10_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 1 r10 c1 r10_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 2 r10 c2 r10_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 3 r10 c3 r10_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 4 r10 c4 r10_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 5 r10 c5 r10_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 6 r10 c6 r10_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 7 r10 c7 r10_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 8 r10 c8 r10_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 9 r10 c9 r10_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 10 r10 c10 r10_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 11 r10 c11 r10_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 12 r10 c12 r10_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 13 r10 c13 r10_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 14 r10 c14 r10_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 15 r10 c15 r10_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 16 r10 c16 r10_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 17 r10 c17 r10_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 18 r10 c18 r10_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 19 r10 c19 r10_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 20 r10 c20 r10_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 21 r10 c21 r10_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 22 r10 c22 r10_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 10 23 r10 c23 r10_exact c23_exact]
    decide +kernel
#print axioms row10
theorem row11 (k:Nat)(hk:k<24):residual 11 k=zero6:=by
  have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, residual_slim_eq 11 0 r11 c0 r11_exact c0_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 1 r11 c1 r11_exact c1_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 2 r11 c2 r11_exact c2_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 3 r11 c3 r11_exact c3_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 4 r11 c4 r11_exact c4_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 5 r11 c5 r11_exact c5_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 6 r11 c6 r11_exact c6_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 7 r11 c7 r11_exact c7_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 8 r11 c8 r11_exact c8_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 9 r11 c9 r11_exact c9_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 10 r11 c10 r11_exact c10_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 11 r11 c11 r11_exact c11_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 12 r11 c12 r11_exact c12_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 13 r11 c13 r11_exact c13_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 14 r11 c14 r11_exact c14_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 15 r11 c15 r11_exact c15_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 16 r11 c16 r11_exact c16_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 17 r11 c17 r11_exact c17_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 18 r11 c18 r11_exact c18_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 19 r11 c19 r11_exact c19_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 20 r11 c20 r11_exact c20_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 21 r11 c21 r11_exact c21_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 22 r11 c22 r11_exact c22_exact]
    decide +kernel
  · rw [h, residual_slim_eq 11 23 r11 c23 r11_exact c23_exact]
    decide +kernel
#print axioms row11

end D6Direct566Proofs
