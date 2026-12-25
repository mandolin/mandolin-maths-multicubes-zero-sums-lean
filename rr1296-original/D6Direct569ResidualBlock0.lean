import D6Direct569Data
import D6Direct568All
namespace D6Direct569Proofs
open D6Direct569Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row0 (k:Nat)(hk:k<24):residual 0 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 0 0 r0 c0 r0_exact c0_exact]
   have E:=D6Direct568Checks.direct568_all 0 0 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 0 D6Direct568Data.r0 D6Direct568Data.c0 D6Direct568Data.r0_exact D6Direct568Data.c0_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 1 r0 c1 r0_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 0 2 r0 c2 r0_exact c2_exact]
   have E:=D6Direct568Checks.direct568_all 0 2 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 2 D6Direct568Data.r0 D6Direct568Data.c2 D6Direct568Data.r0_exact D6Direct568Data.c2_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 3 r0 c3 r0_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 0 4 r0 c4 r0_exact c4_exact]
   have E:=D6Direct568Checks.direct568_all 0 4 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 4 D6Direct568Data.r0 D6Direct568Data.c4 D6Direct568Data.r0_exact D6Direct568Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 5 r0 c5 r0_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 0 6 r0 c6 r0_exact c6_exact]
   have E:=D6Direct568Checks.direct568_all 0 6 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 6 D6Direct568Data.r0 D6Direct568Data.c6 D6Direct568Data.r0_exact D6Direct568Data.c6_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 7 r0 c7 r0_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 0 8 r0 c8 r0_exact c8_exact]
   have E:=D6Direct568Checks.direct568_all 0 8 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 8 D6Direct568Data.r0 D6Direct568Data.c8 D6Direct568Data.r0_exact D6Direct568Data.c8_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 9 r0 c9 r0_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 0 10 r0 c10 r0_exact c10_exact]
   have E:=D6Direct568Checks.direct568_all 0 10 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 10 D6Direct568Data.r0 D6Direct568Data.c10 D6Direct568Data.r0_exact D6Direct568Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 11 r0 c11 r0_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 0 12 r0 c12 r0_exact c12_exact]
   have E:=D6Direct568Checks.direct568_all 0 12 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 12 D6Direct568Data.r0 D6Direct568Data.c12 D6Direct568Data.r0_exact D6Direct568Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 13 r0 c13 r0_exact c13_exact]
   have E:=D6Direct568Checks.direct568_all 0 13 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 13 D6Direct568Data.r0 D6Direct568Data.c13 D6Direct568Data.r0_exact D6Direct568Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 14 r0 c14 r0_exact c14_exact]
   have E:=D6Direct568Checks.direct568_all 0 14 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 14 D6Direct568Data.r0 D6Direct568Data.c14 D6Direct568Data.r0_exact D6Direct568Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 15 r0 c15 r0_exact c15_exact]
   have E:=D6Direct568Checks.direct568_all 0 15 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 15 D6Direct568Data.r0 D6Direct568Data.c15 D6Direct568Data.r0_exact D6Direct568Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 16 r0 c16 r0_exact c16_exact]
   have E:=D6Direct568Checks.direct568_all 0 16 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 16 D6Direct568Data.r0 D6Direct568Data.c16 D6Direct568Data.r0_exact D6Direct568Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 17 r0 c17 r0_exact c17_exact]
   have E:=D6Direct568Checks.direct568_all 0 17 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 17 D6Direct568Data.r0 D6Direct568Data.c17 D6Direct568Data.r0_exact D6Direct568Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 18 r0 c18 r0_exact c18_exact]
   have E:=D6Direct568Checks.direct568_all 0 18 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 18 D6Direct568Data.r0 D6Direct568Data.c18 D6Direct568Data.r0_exact D6Direct568Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 19 r0 c19 r0_exact c19_exact]
   have E:=D6Direct568Checks.direct568_all 0 19 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 19 D6Direct568Data.r0 D6Direct568Data.c19 D6Direct568Data.r0_exact D6Direct568Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 20 r0 c20 r0_exact c20_exact]
   have E:=D6Direct568Checks.direct568_all 0 20 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 20 D6Direct568Data.r0 D6Direct568Data.c20 D6Direct568Data.r0_exact D6Direct568Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 21 r0 c21 r0_exact c21_exact]
   have E:=D6Direct568Checks.direct568_all 0 21 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 21 D6Direct568Data.r0 D6Direct568Data.c21 D6Direct568Data.r0_exact D6Direct568Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 22 r0 c22 r0_exact c22_exact]
   have E:=D6Direct568Checks.direct568_all 0 22 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 22 D6Direct568Data.r0 D6Direct568Data.c22 D6Direct568Data.r0_exact D6Direct568Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 0 23 r0 c23 r0_exact c23_exact]
   have E:=D6Direct568Checks.direct568_all 0 23 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 0 23 D6Direct568Data.r0 D6Direct568Data.c23 D6Direct568Data.r0_exact D6Direct568Data.c23_exact] at E
   exact E
#print axioms row0
theorem row1 (k:Nat)(hk:k<24):residual 1 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 1 0 r1 c0 r1_exact c0_exact]
   have E:=D6Direct568Checks.direct568_all 1 0 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 0 D6Direct568Data.r1 D6Direct568Data.c0 D6Direct568Data.r1_exact D6Direct568Data.c0_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 1 r1 c1 r1_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 1 2 r1 c2 r1_exact c2_exact]
   have E:=D6Direct568Checks.direct568_all 1 2 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 2 D6Direct568Data.r1 D6Direct568Data.c2 D6Direct568Data.r1_exact D6Direct568Data.c2_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 3 r1 c3 r1_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 1 4 r1 c4 r1_exact c4_exact]
   have E:=D6Direct568Checks.direct568_all 1 4 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 4 D6Direct568Data.r1 D6Direct568Data.c4 D6Direct568Data.r1_exact D6Direct568Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 5 r1 c5 r1_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 1 6 r1 c6 r1_exact c6_exact]
   have E:=D6Direct568Checks.direct568_all 1 6 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 6 D6Direct568Data.r1 D6Direct568Data.c6 D6Direct568Data.r1_exact D6Direct568Data.c6_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 7 r1 c7 r1_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 1 8 r1 c8 r1_exact c8_exact]
   have E:=D6Direct568Checks.direct568_all 1 8 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 8 D6Direct568Data.r1 D6Direct568Data.c8 D6Direct568Data.r1_exact D6Direct568Data.c8_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 9 r1 c9 r1_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 1 10 r1 c10 r1_exact c10_exact]
   have E:=D6Direct568Checks.direct568_all 1 10 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 10 D6Direct568Data.r1 D6Direct568Data.c10 D6Direct568Data.r1_exact D6Direct568Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 11 r1 c11 r1_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 1 12 r1 c12 r1_exact c12_exact]
   have E:=D6Direct568Checks.direct568_all 1 12 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 12 D6Direct568Data.r1 D6Direct568Data.c12 D6Direct568Data.r1_exact D6Direct568Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 13 r1 c13 r1_exact c13_exact]
   have E:=D6Direct568Checks.direct568_all 1 13 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 13 D6Direct568Data.r1 D6Direct568Data.c13 D6Direct568Data.r1_exact D6Direct568Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 14 r1 c14 r1_exact c14_exact]
   have E:=D6Direct568Checks.direct568_all 1 14 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 14 D6Direct568Data.r1 D6Direct568Data.c14 D6Direct568Data.r1_exact D6Direct568Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 15 r1 c15 r1_exact c15_exact]
   have E:=D6Direct568Checks.direct568_all 1 15 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 15 D6Direct568Data.r1 D6Direct568Data.c15 D6Direct568Data.r1_exact D6Direct568Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 16 r1 c16 r1_exact c16_exact]
   have E:=D6Direct568Checks.direct568_all 1 16 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 16 D6Direct568Data.r1 D6Direct568Data.c16 D6Direct568Data.r1_exact D6Direct568Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 17 r1 c17 r1_exact c17_exact]
   have E:=D6Direct568Checks.direct568_all 1 17 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 17 D6Direct568Data.r1 D6Direct568Data.c17 D6Direct568Data.r1_exact D6Direct568Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 18 r1 c18 r1_exact c18_exact]
   have E:=D6Direct568Checks.direct568_all 1 18 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 18 D6Direct568Data.r1 D6Direct568Data.c18 D6Direct568Data.r1_exact D6Direct568Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 19 r1 c19 r1_exact c19_exact]
   have E:=D6Direct568Checks.direct568_all 1 19 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 19 D6Direct568Data.r1 D6Direct568Data.c19 D6Direct568Data.r1_exact D6Direct568Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 20 r1 c20 r1_exact c20_exact]
   have E:=D6Direct568Checks.direct568_all 1 20 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 20 D6Direct568Data.r1 D6Direct568Data.c20 D6Direct568Data.r1_exact D6Direct568Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 21 r1 c21 r1_exact c21_exact]
   have E:=D6Direct568Checks.direct568_all 1 21 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 21 D6Direct568Data.r1 D6Direct568Data.c21 D6Direct568Data.r1_exact D6Direct568Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 22 r1 c22 r1_exact c22_exact]
   have E:=D6Direct568Checks.direct568_all 1 22 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 22 D6Direct568Data.r1 D6Direct568Data.c22 D6Direct568Data.r1_exact D6Direct568Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 1 23 r1 c23 r1_exact c23_exact]
   have E:=D6Direct568Checks.direct568_all 1 23 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 1 23 D6Direct568Data.r1 D6Direct568Data.c23 D6Direct568Data.r1_exact D6Direct568Data.c23_exact] at E
   exact E
#print axioms row1
theorem row2 (k:Nat)(hk:k<24):residual 2 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 2 0 r2 c0 r2_exact c0_exact]
   have E:=D6Direct568Checks.direct568_all 2 0 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 0 D6Direct568Data.r2 D6Direct568Data.c0 D6Direct568Data.r2_exact D6Direct568Data.c0_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 1 r2 c1 r2_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 2 2 r2 c2 r2_exact c2_exact]
   have E:=D6Direct568Checks.direct568_all 2 2 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 2 D6Direct568Data.r2 D6Direct568Data.c2 D6Direct568Data.r2_exact D6Direct568Data.c2_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 3 r2 c3 r2_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 2 4 r2 c4 r2_exact c4_exact]
   have E:=D6Direct568Checks.direct568_all 2 4 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 4 D6Direct568Data.r2 D6Direct568Data.c4 D6Direct568Data.r2_exact D6Direct568Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 5 r2 c5 r2_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 2 6 r2 c6 r2_exact c6_exact]
   have E:=D6Direct568Checks.direct568_all 2 6 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 6 D6Direct568Data.r2 D6Direct568Data.c6 D6Direct568Data.r2_exact D6Direct568Data.c6_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 7 r2 c7 r2_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 2 8 r2 c8 r2_exact c8_exact]
   have E:=D6Direct568Checks.direct568_all 2 8 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 8 D6Direct568Data.r2 D6Direct568Data.c8 D6Direct568Data.r2_exact D6Direct568Data.c8_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 9 r2 c9 r2_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 2 10 r2 c10 r2_exact c10_exact]
   have E:=D6Direct568Checks.direct568_all 2 10 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 10 D6Direct568Data.r2 D6Direct568Data.c10 D6Direct568Data.r2_exact D6Direct568Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 11 r2 c11 r2_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 2 12 r2 c12 r2_exact c12_exact]
   have E:=D6Direct568Checks.direct568_all 2 12 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 12 D6Direct568Data.r2 D6Direct568Data.c12 D6Direct568Data.r2_exact D6Direct568Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 13 r2 c13 r2_exact c13_exact]
   have E:=D6Direct568Checks.direct568_all 2 13 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 13 D6Direct568Data.r2 D6Direct568Data.c13 D6Direct568Data.r2_exact D6Direct568Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 14 r2 c14 r2_exact c14_exact]
   have E:=D6Direct568Checks.direct568_all 2 14 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 14 D6Direct568Data.r2 D6Direct568Data.c14 D6Direct568Data.r2_exact D6Direct568Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 15 r2 c15 r2_exact c15_exact]
   have E:=D6Direct568Checks.direct568_all 2 15 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 15 D6Direct568Data.r2 D6Direct568Data.c15 D6Direct568Data.r2_exact D6Direct568Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 16 r2 c16 r2_exact c16_exact]
   have E:=D6Direct568Checks.direct568_all 2 16 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 16 D6Direct568Data.r2 D6Direct568Data.c16 D6Direct568Data.r2_exact D6Direct568Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 17 r2 c17 r2_exact c17_exact]
   have E:=D6Direct568Checks.direct568_all 2 17 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 17 D6Direct568Data.r2 D6Direct568Data.c17 D6Direct568Data.r2_exact D6Direct568Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 18 r2 c18 r2_exact c18_exact]
   have E:=D6Direct568Checks.direct568_all 2 18 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 18 D6Direct568Data.r2 D6Direct568Data.c18 D6Direct568Data.r2_exact D6Direct568Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 19 r2 c19 r2_exact c19_exact]
   have E:=D6Direct568Checks.direct568_all 2 19 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 19 D6Direct568Data.r2 D6Direct568Data.c19 D6Direct568Data.r2_exact D6Direct568Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 20 r2 c20 r2_exact c20_exact]
   have E:=D6Direct568Checks.direct568_all 2 20 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 20 D6Direct568Data.r2 D6Direct568Data.c20 D6Direct568Data.r2_exact D6Direct568Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 21 r2 c21 r2_exact c21_exact]
   have E:=D6Direct568Checks.direct568_all 2 21 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 21 D6Direct568Data.r2 D6Direct568Data.c21 D6Direct568Data.r2_exact D6Direct568Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 22 r2 c22 r2_exact c22_exact]
   have E:=D6Direct568Checks.direct568_all 2 22 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 22 D6Direct568Data.r2 D6Direct568Data.c22 D6Direct568Data.r2_exact D6Direct568Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 2 23 r2 c23 r2_exact c23_exact]
   have E:=D6Direct568Checks.direct568_all 2 23 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 2 23 D6Direct568Data.r2 D6Direct568Data.c23 D6Direct568Data.r2_exact D6Direct568Data.c23_exact] at E
   exact E
#print axioms row2
end D6Direct569Proofs
