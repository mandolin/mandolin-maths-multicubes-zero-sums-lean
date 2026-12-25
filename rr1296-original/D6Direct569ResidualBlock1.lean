import D6Direct569Data
import D6Direct568All
namespace D6Direct569Proofs
open D6Direct569Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row3 (k:Nat)(hk:k<24):residual 3 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 3 0 r3 c0 r3_exact c0_exact]
   have E:=D6Direct568Checks.direct568_all 3 0 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 0 D6Direct568Data.r3 D6Direct568Data.c0 D6Direct568Data.r3_exact D6Direct568Data.c0_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 1 r3 c1 r3_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 3 2 r3 c2 r3_exact c2_exact]
   have E:=D6Direct568Checks.direct568_all 3 2 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 2 D6Direct568Data.r3 D6Direct568Data.c2 D6Direct568Data.r3_exact D6Direct568Data.c2_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 3 r3 c3 r3_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 3 4 r3 c4 r3_exact c4_exact]
   have E:=D6Direct568Checks.direct568_all 3 4 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 4 D6Direct568Data.r3 D6Direct568Data.c4 D6Direct568Data.r3_exact D6Direct568Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 5 r3 c5 r3_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 3 6 r3 c6 r3_exact c6_exact]
   have E:=D6Direct568Checks.direct568_all 3 6 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 6 D6Direct568Data.r3 D6Direct568Data.c6 D6Direct568Data.r3_exact D6Direct568Data.c6_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 7 r3 c7 r3_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 3 8 r3 c8 r3_exact c8_exact]
   have E:=D6Direct568Checks.direct568_all 3 8 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 8 D6Direct568Data.r3 D6Direct568Data.c8 D6Direct568Data.r3_exact D6Direct568Data.c8_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 9 r3 c9 r3_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 3 10 r3 c10 r3_exact c10_exact]
   have E:=D6Direct568Checks.direct568_all 3 10 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 10 D6Direct568Data.r3 D6Direct568Data.c10 D6Direct568Data.r3_exact D6Direct568Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 11 r3 c11 r3_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 3 12 r3 c12 r3_exact c12_exact]
   have E:=D6Direct568Checks.direct568_all 3 12 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 12 D6Direct568Data.r3 D6Direct568Data.c12 D6Direct568Data.r3_exact D6Direct568Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 13 r3 c13 r3_exact c13_exact]
   have E:=D6Direct568Checks.direct568_all 3 13 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 13 D6Direct568Data.r3 D6Direct568Data.c13 D6Direct568Data.r3_exact D6Direct568Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 14 r3 c14 r3_exact c14_exact]
   have E:=D6Direct568Checks.direct568_all 3 14 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 14 D6Direct568Data.r3 D6Direct568Data.c14 D6Direct568Data.r3_exact D6Direct568Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 15 r3 c15 r3_exact c15_exact]
   have E:=D6Direct568Checks.direct568_all 3 15 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 15 D6Direct568Data.r3 D6Direct568Data.c15 D6Direct568Data.r3_exact D6Direct568Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 16 r3 c16 r3_exact c16_exact]
   have E:=D6Direct568Checks.direct568_all 3 16 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 16 D6Direct568Data.r3 D6Direct568Data.c16 D6Direct568Data.r3_exact D6Direct568Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 17 r3 c17 r3_exact c17_exact]
   have E:=D6Direct568Checks.direct568_all 3 17 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 17 D6Direct568Data.r3 D6Direct568Data.c17 D6Direct568Data.r3_exact D6Direct568Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 18 r3 c18 r3_exact c18_exact]
   have E:=D6Direct568Checks.direct568_all 3 18 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 18 D6Direct568Data.r3 D6Direct568Data.c18 D6Direct568Data.r3_exact D6Direct568Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 19 r3 c19 r3_exact c19_exact]
   have E:=D6Direct568Checks.direct568_all 3 19 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 19 D6Direct568Data.r3 D6Direct568Data.c19 D6Direct568Data.r3_exact D6Direct568Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 20 r3 c20 r3_exact c20_exact]
   have E:=D6Direct568Checks.direct568_all 3 20 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 20 D6Direct568Data.r3 D6Direct568Data.c20 D6Direct568Data.r3_exact D6Direct568Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 21 r3 c21 r3_exact c21_exact]
   have E:=D6Direct568Checks.direct568_all 3 21 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 21 D6Direct568Data.r3 D6Direct568Data.c21 D6Direct568Data.r3_exact D6Direct568Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 22 r3 c22 r3_exact c22_exact]
   have E:=D6Direct568Checks.direct568_all 3 22 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 22 D6Direct568Data.r3 D6Direct568Data.c22 D6Direct568Data.r3_exact D6Direct568Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 3 23 r3 c23 r3_exact c23_exact]
   have E:=D6Direct568Checks.direct568_all 3 23 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 3 23 D6Direct568Data.r3 D6Direct568Data.c23 D6Direct568Data.r3_exact D6Direct568Data.c23_exact] at E
   exact E
#print axioms row3
theorem row4 (k:Nat)(hk:k<24):residual 4 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 4 0 r4 c0 r4_exact c0_exact]
   have E:=D6Direct568Checks.direct568_all 4 0 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 0 D6Direct568Data.r4 D6Direct568Data.c0 D6Direct568Data.r4_exact D6Direct568Data.c0_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 1 r4 c1 r4_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 4 2 r4 c2 r4_exact c2_exact]
   have E:=D6Direct568Checks.direct568_all 4 2 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 2 D6Direct568Data.r4 D6Direct568Data.c2 D6Direct568Data.r4_exact D6Direct568Data.c2_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 3 r4 c3 r4_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 4 4 r4 c4 r4_exact c4_exact]
   have E:=D6Direct568Checks.direct568_all 4 4 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 4 D6Direct568Data.r4 D6Direct568Data.c4 D6Direct568Data.r4_exact D6Direct568Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 5 r4 c5 r4_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 4 6 r4 c6 r4_exact c6_exact]
   have E:=D6Direct568Checks.direct568_all 4 6 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 6 D6Direct568Data.r4 D6Direct568Data.c6 D6Direct568Data.r4_exact D6Direct568Data.c6_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 7 r4 c7 r4_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 4 8 r4 c8 r4_exact c8_exact]
   have E:=D6Direct568Checks.direct568_all 4 8 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 8 D6Direct568Data.r4 D6Direct568Data.c8 D6Direct568Data.r4_exact D6Direct568Data.c8_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 9 r4 c9 r4_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 4 10 r4 c10 r4_exact c10_exact]
   have E:=D6Direct568Checks.direct568_all 4 10 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 10 D6Direct568Data.r4 D6Direct568Data.c10 D6Direct568Data.r4_exact D6Direct568Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 11 r4 c11 r4_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 4 12 r4 c12 r4_exact c12_exact]
   have E:=D6Direct568Checks.direct568_all 4 12 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 12 D6Direct568Data.r4 D6Direct568Data.c12 D6Direct568Data.r4_exact D6Direct568Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 13 r4 c13 r4_exact c13_exact]
   have E:=D6Direct568Checks.direct568_all 4 13 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 13 D6Direct568Data.r4 D6Direct568Data.c13 D6Direct568Data.r4_exact D6Direct568Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 14 r4 c14 r4_exact c14_exact]
   have E:=D6Direct568Checks.direct568_all 4 14 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 14 D6Direct568Data.r4 D6Direct568Data.c14 D6Direct568Data.r4_exact D6Direct568Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 15 r4 c15 r4_exact c15_exact]
   have E:=D6Direct568Checks.direct568_all 4 15 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 15 D6Direct568Data.r4 D6Direct568Data.c15 D6Direct568Data.r4_exact D6Direct568Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 16 r4 c16 r4_exact c16_exact]
   have E:=D6Direct568Checks.direct568_all 4 16 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 16 D6Direct568Data.r4 D6Direct568Data.c16 D6Direct568Data.r4_exact D6Direct568Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 17 r4 c17 r4_exact c17_exact]
   have E:=D6Direct568Checks.direct568_all 4 17 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 17 D6Direct568Data.r4 D6Direct568Data.c17 D6Direct568Data.r4_exact D6Direct568Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 18 r4 c18 r4_exact c18_exact]
   have E:=D6Direct568Checks.direct568_all 4 18 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 18 D6Direct568Data.r4 D6Direct568Data.c18 D6Direct568Data.r4_exact D6Direct568Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 19 r4 c19 r4_exact c19_exact]
   have E:=D6Direct568Checks.direct568_all 4 19 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 19 D6Direct568Data.r4 D6Direct568Data.c19 D6Direct568Data.r4_exact D6Direct568Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 20 r4 c20 r4_exact c20_exact]
   have E:=D6Direct568Checks.direct568_all 4 20 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 20 D6Direct568Data.r4 D6Direct568Data.c20 D6Direct568Data.r4_exact D6Direct568Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 21 r4 c21 r4_exact c21_exact]
   have E:=D6Direct568Checks.direct568_all 4 21 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 21 D6Direct568Data.r4 D6Direct568Data.c21 D6Direct568Data.r4_exact D6Direct568Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 22 r4 c22 r4_exact c22_exact]
   have E:=D6Direct568Checks.direct568_all 4 22 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 22 D6Direct568Data.r4 D6Direct568Data.c22 D6Direct568Data.r4_exact D6Direct568Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 4 23 r4 c23 r4_exact c23_exact]
   have E:=D6Direct568Checks.direct568_all 4 23 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 4 23 D6Direct568Data.r4 D6Direct568Data.c23 D6Direct568Data.r4_exact D6Direct568Data.c23_exact] at E
   exact E
#print axioms row4
theorem row5 (k:Nat)(hk:k<24):residual 5 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 5 0 r5 c0 r5_exact c0_exact]
   have E:=D6Direct568Checks.direct568_all 5 0 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 0 D6Direct568Data.r5 D6Direct568Data.c0 D6Direct568Data.r5_exact D6Direct568Data.c0_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 1 r5 c1 r5_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 5 2 r5 c2 r5_exact c2_exact]
   have E:=D6Direct568Checks.direct568_all 5 2 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 2 D6Direct568Data.r5 D6Direct568Data.c2 D6Direct568Data.r5_exact D6Direct568Data.c2_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 3 r5 c3 r5_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 5 4 r5 c4 r5_exact c4_exact]
   have E:=D6Direct568Checks.direct568_all 5 4 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 4 D6Direct568Data.r5 D6Direct568Data.c4 D6Direct568Data.r5_exact D6Direct568Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 5 r5 c5 r5_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 5 6 r5 c6 r5_exact c6_exact]
   have E:=D6Direct568Checks.direct568_all 5 6 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 6 D6Direct568Data.r5 D6Direct568Data.c6 D6Direct568Data.r5_exact D6Direct568Data.c6_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 7 r5 c7 r5_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 5 8 r5 c8 r5_exact c8_exact]
   have E:=D6Direct568Checks.direct568_all 5 8 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 8 D6Direct568Data.r5 D6Direct568Data.c8 D6Direct568Data.r5_exact D6Direct568Data.c8_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 9 r5 c9 r5_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 5 10 r5 c10 r5_exact c10_exact]
   have E:=D6Direct568Checks.direct568_all 5 10 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 10 D6Direct568Data.r5 D6Direct568Data.c10 D6Direct568Data.r5_exact D6Direct568Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 11 r5 c11 r5_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 5 12 r5 c12 r5_exact c12_exact]
   have E:=D6Direct568Checks.direct568_all 5 12 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 12 D6Direct568Data.r5 D6Direct568Data.c12 D6Direct568Data.r5_exact D6Direct568Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 13 r5 c13 r5_exact c13_exact]
   have E:=D6Direct568Checks.direct568_all 5 13 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 13 D6Direct568Data.r5 D6Direct568Data.c13 D6Direct568Data.r5_exact D6Direct568Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 14 r5 c14 r5_exact c14_exact]
   have E:=D6Direct568Checks.direct568_all 5 14 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 14 D6Direct568Data.r5 D6Direct568Data.c14 D6Direct568Data.r5_exact D6Direct568Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 15 r5 c15 r5_exact c15_exact]
   have E:=D6Direct568Checks.direct568_all 5 15 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 15 D6Direct568Data.r5 D6Direct568Data.c15 D6Direct568Data.r5_exact D6Direct568Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 16 r5 c16 r5_exact c16_exact]
   have E:=D6Direct568Checks.direct568_all 5 16 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 16 D6Direct568Data.r5 D6Direct568Data.c16 D6Direct568Data.r5_exact D6Direct568Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 17 r5 c17 r5_exact c17_exact]
   have E:=D6Direct568Checks.direct568_all 5 17 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 17 D6Direct568Data.r5 D6Direct568Data.c17 D6Direct568Data.r5_exact D6Direct568Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 18 r5 c18 r5_exact c18_exact]
   have E:=D6Direct568Checks.direct568_all 5 18 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 18 D6Direct568Data.r5 D6Direct568Data.c18 D6Direct568Data.r5_exact D6Direct568Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 19 r5 c19 r5_exact c19_exact]
   have E:=D6Direct568Checks.direct568_all 5 19 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 19 D6Direct568Data.r5 D6Direct568Data.c19 D6Direct568Data.r5_exact D6Direct568Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 20 r5 c20 r5_exact c20_exact]
   have E:=D6Direct568Checks.direct568_all 5 20 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 20 D6Direct568Data.r5 D6Direct568Data.c20 D6Direct568Data.r5_exact D6Direct568Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 21 r5 c21 r5_exact c21_exact]
   have E:=D6Direct568Checks.direct568_all 5 21 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 21 D6Direct568Data.r5 D6Direct568Data.c21 D6Direct568Data.r5_exact D6Direct568Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 22 r5 c22 r5_exact c22_exact]
   have E:=D6Direct568Checks.direct568_all 5 22 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 22 D6Direct568Data.r5 D6Direct568Data.c22 D6Direct568Data.r5_exact D6Direct568Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 5 23 r5 c23 r5_exact c23_exact]
   have E:=D6Direct568Checks.direct568_all 5 23 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 5 23 D6Direct568Data.r5 D6Direct568Data.c23 D6Direct568Data.r5_exact D6Direct568Data.c23_exact] at E
   exact E
#print axioms row5
end D6Direct569Proofs
