import D6Direct569Data
import D6Direct568All
namespace D6Direct569Proofs
open D6Direct569Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row6 (k:Nat)(hk:k<24):residual 6 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 6 0 r6 c0 r6_exact c0_exact]
   have E:=D6Direct568Checks.direct568_all 6 0 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 0 D6Direct568Data.r6 D6Direct568Data.c0 D6Direct568Data.r6_exact D6Direct568Data.c0_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 1 r6 c1 r6_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 6 2 r6 c2 r6_exact c2_exact]
   have E:=D6Direct568Checks.direct568_all 6 2 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 2 D6Direct568Data.r6 D6Direct568Data.c2 D6Direct568Data.r6_exact D6Direct568Data.c2_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 3 r6 c3 r6_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 6 4 r6 c4 r6_exact c4_exact]
   have E:=D6Direct568Checks.direct568_all 6 4 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 4 D6Direct568Data.r6 D6Direct568Data.c4 D6Direct568Data.r6_exact D6Direct568Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 5 r6 c5 r6_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 6 6 r6 c6 r6_exact c6_exact]
   have E:=D6Direct568Checks.direct568_all 6 6 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 6 D6Direct568Data.r6 D6Direct568Data.c6 D6Direct568Data.r6_exact D6Direct568Data.c6_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 7 r6 c7 r6_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 6 8 r6 c8 r6_exact c8_exact]
   have E:=D6Direct568Checks.direct568_all 6 8 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 8 D6Direct568Data.r6 D6Direct568Data.c8 D6Direct568Data.r6_exact D6Direct568Data.c8_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 9 r6 c9 r6_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 6 10 r6 c10 r6_exact c10_exact]
   have E:=D6Direct568Checks.direct568_all 6 10 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 10 D6Direct568Data.r6 D6Direct568Data.c10 D6Direct568Data.r6_exact D6Direct568Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 11 r6 c11 r6_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 6 12 r6 c12 r6_exact c12_exact]
   have E:=D6Direct568Checks.direct568_all 6 12 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 12 D6Direct568Data.r6 D6Direct568Data.c12 D6Direct568Data.r6_exact D6Direct568Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 13 r6 c13 r6_exact c13_exact]
   have E:=D6Direct568Checks.direct568_all 6 13 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 13 D6Direct568Data.r6 D6Direct568Data.c13 D6Direct568Data.r6_exact D6Direct568Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 14 r6 c14 r6_exact c14_exact]
   have E:=D6Direct568Checks.direct568_all 6 14 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 14 D6Direct568Data.r6 D6Direct568Data.c14 D6Direct568Data.r6_exact D6Direct568Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 15 r6 c15 r6_exact c15_exact]
   have E:=D6Direct568Checks.direct568_all 6 15 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 15 D6Direct568Data.r6 D6Direct568Data.c15 D6Direct568Data.r6_exact D6Direct568Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 16 r6 c16 r6_exact c16_exact]
   have E:=D6Direct568Checks.direct568_all 6 16 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 16 D6Direct568Data.r6 D6Direct568Data.c16 D6Direct568Data.r6_exact D6Direct568Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 17 r6 c17 r6_exact c17_exact]
   have E:=D6Direct568Checks.direct568_all 6 17 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 17 D6Direct568Data.r6 D6Direct568Data.c17 D6Direct568Data.r6_exact D6Direct568Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 18 r6 c18 r6_exact c18_exact]
   have E:=D6Direct568Checks.direct568_all 6 18 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 18 D6Direct568Data.r6 D6Direct568Data.c18 D6Direct568Data.r6_exact D6Direct568Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 19 r6 c19 r6_exact c19_exact]
   have E:=D6Direct568Checks.direct568_all 6 19 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 19 D6Direct568Data.r6 D6Direct568Data.c19 D6Direct568Data.r6_exact D6Direct568Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 20 r6 c20 r6_exact c20_exact]
   have E:=D6Direct568Checks.direct568_all 6 20 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 20 D6Direct568Data.r6 D6Direct568Data.c20 D6Direct568Data.r6_exact D6Direct568Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 21 r6 c21 r6_exact c21_exact]
   have E:=D6Direct568Checks.direct568_all 6 21 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 21 D6Direct568Data.r6 D6Direct568Data.c21 D6Direct568Data.r6_exact D6Direct568Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 22 r6 c22 r6_exact c22_exact]
   have E:=D6Direct568Checks.direct568_all 6 22 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 22 D6Direct568Data.r6 D6Direct568Data.c22 D6Direct568Data.r6_exact D6Direct568Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 6 23 r6 c23 r6_exact c23_exact]
   have E:=D6Direct568Checks.direct568_all 6 23 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 6 23 D6Direct568Data.r6 D6Direct568Data.c23 D6Direct568Data.r6_exact D6Direct568Data.c23_exact] at E
   exact E
#print axioms row6
theorem row7 (k:Nat)(hk:k<24):residual 7 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 7 0 r7 c0 r7_exact c0_exact]
   have E:=D6Direct568Checks.direct568_all 7 0 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 0 D6Direct568Data.r7 D6Direct568Data.c0 D6Direct568Data.r7_exact D6Direct568Data.c0_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 1 r7 c1 r7_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 7 2 r7 c2 r7_exact c2_exact]
   have E:=D6Direct568Checks.direct568_all 7 2 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 2 D6Direct568Data.r7 D6Direct568Data.c2 D6Direct568Data.r7_exact D6Direct568Data.c2_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 3 r7 c3 r7_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 7 4 r7 c4 r7_exact c4_exact]
   have E:=D6Direct568Checks.direct568_all 7 4 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 4 D6Direct568Data.r7 D6Direct568Data.c4 D6Direct568Data.r7_exact D6Direct568Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 5 r7 c5 r7_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 7 6 r7 c6 r7_exact c6_exact]
   have E:=D6Direct568Checks.direct568_all 7 6 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 6 D6Direct568Data.r7 D6Direct568Data.c6 D6Direct568Data.r7_exact D6Direct568Data.c6_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 7 r7 c7 r7_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 7 8 r7 c8 r7_exact c8_exact]
   have E:=D6Direct568Checks.direct568_all 7 8 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 8 D6Direct568Data.r7 D6Direct568Data.c8 D6Direct568Data.r7_exact D6Direct568Data.c8_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 9 r7 c9 r7_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 7 10 r7 c10 r7_exact c10_exact]
   have E:=D6Direct568Checks.direct568_all 7 10 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 10 D6Direct568Data.r7 D6Direct568Data.c10 D6Direct568Data.r7_exact D6Direct568Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 11 r7 c11 r7_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 7 12 r7 c12 r7_exact c12_exact]
   have E:=D6Direct568Checks.direct568_all 7 12 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 12 D6Direct568Data.r7 D6Direct568Data.c12 D6Direct568Data.r7_exact D6Direct568Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 13 r7 c13 r7_exact c13_exact]
   have E:=D6Direct568Checks.direct568_all 7 13 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 13 D6Direct568Data.r7 D6Direct568Data.c13 D6Direct568Data.r7_exact D6Direct568Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 14 r7 c14 r7_exact c14_exact]
   have E:=D6Direct568Checks.direct568_all 7 14 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 14 D6Direct568Data.r7 D6Direct568Data.c14 D6Direct568Data.r7_exact D6Direct568Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 15 r7 c15 r7_exact c15_exact]
   have E:=D6Direct568Checks.direct568_all 7 15 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 15 D6Direct568Data.r7 D6Direct568Data.c15 D6Direct568Data.r7_exact D6Direct568Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 16 r7 c16 r7_exact c16_exact]
   have E:=D6Direct568Checks.direct568_all 7 16 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 16 D6Direct568Data.r7 D6Direct568Data.c16 D6Direct568Data.r7_exact D6Direct568Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 17 r7 c17 r7_exact c17_exact]
   have E:=D6Direct568Checks.direct568_all 7 17 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 17 D6Direct568Data.r7 D6Direct568Data.c17 D6Direct568Data.r7_exact D6Direct568Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 18 r7 c18 r7_exact c18_exact]
   have E:=D6Direct568Checks.direct568_all 7 18 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 18 D6Direct568Data.r7 D6Direct568Data.c18 D6Direct568Data.r7_exact D6Direct568Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 19 r7 c19 r7_exact c19_exact]
   have E:=D6Direct568Checks.direct568_all 7 19 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 19 D6Direct568Data.r7 D6Direct568Data.c19 D6Direct568Data.r7_exact D6Direct568Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 20 r7 c20 r7_exact c20_exact]
   have E:=D6Direct568Checks.direct568_all 7 20 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 20 D6Direct568Data.r7 D6Direct568Data.c20 D6Direct568Data.r7_exact D6Direct568Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 21 r7 c21 r7_exact c21_exact]
   have E:=D6Direct568Checks.direct568_all 7 21 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 21 D6Direct568Data.r7 D6Direct568Data.c21 D6Direct568Data.r7_exact D6Direct568Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 22 r7 c22 r7_exact c22_exact]
   have E:=D6Direct568Checks.direct568_all 7 22 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 22 D6Direct568Data.r7 D6Direct568Data.c22 D6Direct568Data.r7_exact D6Direct568Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 7 23 r7 c23 r7_exact c23_exact]
   have E:=D6Direct568Checks.direct568_all 7 23 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 7 23 D6Direct568Data.r7 D6Direct568Data.c23 D6Direct568Data.r7_exact D6Direct568Data.c23_exact] at E
   exact E
#print axioms row7
theorem row8 (k:Nat)(hk:k<24):residual 8 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 8 0 r8 c0 r8_exact c0_exact]
   have E:=D6Direct568Checks.direct568_all 8 0 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 0 D6Direct568Data.r8 D6Direct568Data.c0 D6Direct568Data.r8_exact D6Direct568Data.c0_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 1 r8 c1 r8_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 8 2 r8 c2 r8_exact c2_exact]
   have E:=D6Direct568Checks.direct568_all 8 2 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 2 D6Direct568Data.r8 D6Direct568Data.c2 D6Direct568Data.r8_exact D6Direct568Data.c2_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 3 r8 c3 r8_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 8 4 r8 c4 r8_exact c4_exact]
   have E:=D6Direct568Checks.direct568_all 8 4 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 4 D6Direct568Data.r8 D6Direct568Data.c4 D6Direct568Data.r8_exact D6Direct568Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 5 r8 c5 r8_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 8 6 r8 c6 r8_exact c6_exact]
   have E:=D6Direct568Checks.direct568_all 8 6 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 6 D6Direct568Data.r8 D6Direct568Data.c6 D6Direct568Data.r8_exact D6Direct568Data.c6_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 7 r8 c7 r8_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 8 8 r8 c8 r8_exact c8_exact]
   have E:=D6Direct568Checks.direct568_all 8 8 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 8 D6Direct568Data.r8 D6Direct568Data.c8 D6Direct568Data.r8_exact D6Direct568Data.c8_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 9 r8 c9 r8_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 8 10 r8 c10 r8_exact c10_exact]
   have E:=D6Direct568Checks.direct568_all 8 10 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 10 D6Direct568Data.r8 D6Direct568Data.c10 D6Direct568Data.r8_exact D6Direct568Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 11 r8 c11 r8_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 8 12 r8 c12 r8_exact c12_exact]
   have E:=D6Direct568Checks.direct568_all 8 12 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 12 D6Direct568Data.r8 D6Direct568Data.c12 D6Direct568Data.r8_exact D6Direct568Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 13 r8 c13 r8_exact c13_exact]
   have E:=D6Direct568Checks.direct568_all 8 13 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 13 D6Direct568Data.r8 D6Direct568Data.c13 D6Direct568Data.r8_exact D6Direct568Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 14 r8 c14 r8_exact c14_exact]
   have E:=D6Direct568Checks.direct568_all 8 14 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 14 D6Direct568Data.r8 D6Direct568Data.c14 D6Direct568Data.r8_exact D6Direct568Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 15 r8 c15 r8_exact c15_exact]
   have E:=D6Direct568Checks.direct568_all 8 15 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 15 D6Direct568Data.r8 D6Direct568Data.c15 D6Direct568Data.r8_exact D6Direct568Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 16 r8 c16 r8_exact c16_exact]
   have E:=D6Direct568Checks.direct568_all 8 16 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 16 D6Direct568Data.r8 D6Direct568Data.c16 D6Direct568Data.r8_exact D6Direct568Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 17 r8 c17 r8_exact c17_exact]
   have E:=D6Direct568Checks.direct568_all 8 17 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 17 D6Direct568Data.r8 D6Direct568Data.c17 D6Direct568Data.r8_exact D6Direct568Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 18 r8 c18 r8_exact c18_exact]
   have E:=D6Direct568Checks.direct568_all 8 18 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 18 D6Direct568Data.r8 D6Direct568Data.c18 D6Direct568Data.r8_exact D6Direct568Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 19 r8 c19 r8_exact c19_exact]
   have E:=D6Direct568Checks.direct568_all 8 19 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 19 D6Direct568Data.r8 D6Direct568Data.c19 D6Direct568Data.r8_exact D6Direct568Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 20 r8 c20 r8_exact c20_exact]
   have E:=D6Direct568Checks.direct568_all 8 20 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 20 D6Direct568Data.r8 D6Direct568Data.c20 D6Direct568Data.r8_exact D6Direct568Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 21 r8 c21 r8_exact c21_exact]
   have E:=D6Direct568Checks.direct568_all 8 21 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 21 D6Direct568Data.r8 D6Direct568Data.c21 D6Direct568Data.r8_exact D6Direct568Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 22 r8 c22 r8_exact c22_exact]
   have E:=D6Direct568Checks.direct568_all 8 22 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 22 D6Direct568Data.r8 D6Direct568Data.c22 D6Direct568Data.r8_exact D6Direct568Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 8 23 r8 c23 r8_exact c23_exact]
   have E:=D6Direct568Checks.direct568_all 8 23 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 8 23 D6Direct568Data.r8 D6Direct568Data.c23 D6Direct568Data.r8_exact D6Direct568Data.c23_exact] at E
   exact E
#print axioms row8
end D6Direct569Proofs
