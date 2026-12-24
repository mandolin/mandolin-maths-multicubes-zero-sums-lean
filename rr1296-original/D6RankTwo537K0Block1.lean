import D6RankTwo537K0Data
namespace D6RankTwo537K0Block1
open D6RankTwo537Coeff D6RankTwo537K0Data
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem cross1 (j:Nat)(hj1:17≤j)(hj2:j<34):crossI 0 j:=by
 unfold crossI updatedI
 rw [v0_exact,w0_exact]
 have h:j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
 · rw [h];decide +kernel
#print axioms cross1
end D6RankTwo537K0Block1
