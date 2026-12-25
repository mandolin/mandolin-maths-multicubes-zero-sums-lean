import D6Direct569Data
import D6Direct568All
namespace D6Direct569Proofs
open D6Direct569Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row9 (k:Nat)(hk:k<24):residual 9 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 9 0 r9 c0 r9_exact c0_exact]
   have E:=D6Direct568Checks.direct568_all 9 0 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 0 D6Direct568Data.r9 D6Direct568Data.c0 D6Direct568Data.r9_exact D6Direct568Data.c0_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 1 r9 c1 r9_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 9 2 r9 c2 r9_exact c2_exact]
   have E:=D6Direct568Checks.direct568_all 9 2 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 2 D6Direct568Data.r9 D6Direct568Data.c2 D6Direct568Data.r9_exact D6Direct568Data.c2_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 3 r9 c3 r9_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 9 4 r9 c4 r9_exact c4_exact]
   have E:=D6Direct568Checks.direct568_all 9 4 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 4 D6Direct568Data.r9 D6Direct568Data.c4 D6Direct568Data.r9_exact D6Direct568Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 5 r9 c5 r9_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 9 6 r9 c6 r9_exact c6_exact]
   have E:=D6Direct568Checks.direct568_all 9 6 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 6 D6Direct568Data.r9 D6Direct568Data.c6 D6Direct568Data.r9_exact D6Direct568Data.c6_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 7 r9 c7 r9_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 9 8 r9 c8 r9_exact c8_exact]
   have E:=D6Direct568Checks.direct568_all 9 8 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 8 D6Direct568Data.r9 D6Direct568Data.c8 D6Direct568Data.r9_exact D6Direct568Data.c8_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 9 r9 c9 r9_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 9 10 r9 c10 r9_exact c10_exact]
   have E:=D6Direct568Checks.direct568_all 9 10 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 10 D6Direct568Data.r9 D6Direct568Data.c10 D6Direct568Data.r9_exact D6Direct568Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 11 r9 c11 r9_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 9 12 r9 c12 r9_exact c12_exact]
   have E:=D6Direct568Checks.direct568_all 9 12 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 12 D6Direct568Data.r9 D6Direct568Data.c12 D6Direct568Data.r9_exact D6Direct568Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 13 r9 c13 r9_exact c13_exact]
   have E:=D6Direct568Checks.direct568_all 9 13 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 13 D6Direct568Data.r9 D6Direct568Data.c13 D6Direct568Data.r9_exact D6Direct568Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 14 r9 c14 r9_exact c14_exact]
   have E:=D6Direct568Checks.direct568_all 9 14 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 14 D6Direct568Data.r9 D6Direct568Data.c14 D6Direct568Data.r9_exact D6Direct568Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 15 r9 c15 r9_exact c15_exact]
   have E:=D6Direct568Checks.direct568_all 9 15 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 15 D6Direct568Data.r9 D6Direct568Data.c15 D6Direct568Data.r9_exact D6Direct568Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 16 r9 c16 r9_exact c16_exact]
   have E:=D6Direct568Checks.direct568_all 9 16 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 16 D6Direct568Data.r9 D6Direct568Data.c16 D6Direct568Data.r9_exact D6Direct568Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 17 r9 c17 r9_exact c17_exact]
   have E:=D6Direct568Checks.direct568_all 9 17 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 17 D6Direct568Data.r9 D6Direct568Data.c17 D6Direct568Data.r9_exact D6Direct568Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 18 r9 c18 r9_exact c18_exact]
   have E:=D6Direct568Checks.direct568_all 9 18 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 18 D6Direct568Data.r9 D6Direct568Data.c18 D6Direct568Data.r9_exact D6Direct568Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 19 r9 c19 r9_exact c19_exact]
   have E:=D6Direct568Checks.direct568_all 9 19 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 19 D6Direct568Data.r9 D6Direct568Data.c19 D6Direct568Data.r9_exact D6Direct568Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 20 r9 c20 r9_exact c20_exact]
   have E:=D6Direct568Checks.direct568_all 9 20 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 20 D6Direct568Data.r9 D6Direct568Data.c20 D6Direct568Data.r9_exact D6Direct568Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 21 r9 c21 r9_exact c21_exact]
   have E:=D6Direct568Checks.direct568_all 9 21 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 21 D6Direct568Data.r9 D6Direct568Data.c21 D6Direct568Data.r9_exact D6Direct568Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 22 r9 c22 r9_exact c22_exact]
   have E:=D6Direct568Checks.direct568_all 9 22 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 22 D6Direct568Data.r9 D6Direct568Data.c22 D6Direct568Data.r9_exact D6Direct568Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 9 23 r9 c23 r9_exact c23_exact]
   have E:=D6Direct568Checks.direct568_all 9 23 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 9 23 D6Direct568Data.r9 D6Direct568Data.c23 D6Direct568Data.r9_exact D6Direct568Data.c23_exact] at E
   exact E
#print axioms row9
theorem row10 (k:Nat)(hk:k<24):residual 10 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 10 0 r10 c0 r10_exact c0_exact]
   have E:=D6Direct568Checks.direct568_all 10 0 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 0 D6Direct568Data.r10 D6Direct568Data.c0 D6Direct568Data.r10_exact D6Direct568Data.c0_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 1 r10 c1 r10_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 10 2 r10 c2 r10_exact c2_exact]
   have E:=D6Direct568Checks.direct568_all 10 2 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 2 D6Direct568Data.r10 D6Direct568Data.c2 D6Direct568Data.r10_exact D6Direct568Data.c2_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 3 r10 c3 r10_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 10 4 r10 c4 r10_exact c4_exact]
   have E:=D6Direct568Checks.direct568_all 10 4 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 4 D6Direct568Data.r10 D6Direct568Data.c4 D6Direct568Data.r10_exact D6Direct568Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 5 r10 c5 r10_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 10 6 r10 c6 r10_exact c6_exact]
   have E:=D6Direct568Checks.direct568_all 10 6 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 6 D6Direct568Data.r10 D6Direct568Data.c6 D6Direct568Data.r10_exact D6Direct568Data.c6_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 7 r10 c7 r10_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 10 8 r10 c8 r10_exact c8_exact]
   have E:=D6Direct568Checks.direct568_all 10 8 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 8 D6Direct568Data.r10 D6Direct568Data.c8 D6Direct568Data.r10_exact D6Direct568Data.c8_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 9 r10 c9 r10_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 10 10 r10 c10 r10_exact c10_exact]
   have E:=D6Direct568Checks.direct568_all 10 10 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 10 D6Direct568Data.r10 D6Direct568Data.c10 D6Direct568Data.r10_exact D6Direct568Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 11 r10 c11 r10_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 10 12 r10 c12 r10_exact c12_exact]
   have E:=D6Direct568Checks.direct568_all 10 12 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 12 D6Direct568Data.r10 D6Direct568Data.c12 D6Direct568Data.r10_exact D6Direct568Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 13 r10 c13 r10_exact c13_exact]
   have E:=D6Direct568Checks.direct568_all 10 13 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 13 D6Direct568Data.r10 D6Direct568Data.c13 D6Direct568Data.r10_exact D6Direct568Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 14 r10 c14 r10_exact c14_exact]
   have E:=D6Direct568Checks.direct568_all 10 14 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 14 D6Direct568Data.r10 D6Direct568Data.c14 D6Direct568Data.r10_exact D6Direct568Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 15 r10 c15 r10_exact c15_exact]
   have E:=D6Direct568Checks.direct568_all 10 15 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 15 D6Direct568Data.r10 D6Direct568Data.c15 D6Direct568Data.r10_exact D6Direct568Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 16 r10 c16 r10_exact c16_exact]
   have E:=D6Direct568Checks.direct568_all 10 16 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 16 D6Direct568Data.r10 D6Direct568Data.c16 D6Direct568Data.r10_exact D6Direct568Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 17 r10 c17 r10_exact c17_exact]
   have E:=D6Direct568Checks.direct568_all 10 17 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 17 D6Direct568Data.r10 D6Direct568Data.c17 D6Direct568Data.r10_exact D6Direct568Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 18 r10 c18 r10_exact c18_exact]
   have E:=D6Direct568Checks.direct568_all 10 18 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 18 D6Direct568Data.r10 D6Direct568Data.c18 D6Direct568Data.r10_exact D6Direct568Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 19 r10 c19 r10_exact c19_exact]
   have E:=D6Direct568Checks.direct568_all 10 19 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 19 D6Direct568Data.r10 D6Direct568Data.c19 D6Direct568Data.r10_exact D6Direct568Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 20 r10 c20 r10_exact c20_exact]
   have E:=D6Direct568Checks.direct568_all 10 20 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 20 D6Direct568Data.r10 D6Direct568Data.c20 D6Direct568Data.r10_exact D6Direct568Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 21 r10 c21 r10_exact c21_exact]
   have E:=D6Direct568Checks.direct568_all 10 21 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 21 D6Direct568Data.r10 D6Direct568Data.c21 D6Direct568Data.r10_exact D6Direct568Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 22 r10 c22 r10_exact c22_exact]
   have E:=D6Direct568Checks.direct568_all 10 22 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 22 D6Direct568Data.r10 D6Direct568Data.c22 D6Direct568Data.r10_exact D6Direct568Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 10 23 r10 c23 r10_exact c23_exact]
   have E:=D6Direct568Checks.direct568_all 10 23 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 10 23 D6Direct568Data.r10 D6Direct568Data.c23 D6Direct568Data.r10_exact D6Direct568Data.c23_exact] at E
   exact E
#print axioms row10
theorem row11 (k:Nat)(hk:k<24):residual 11 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 11 0 r11 c0 r11_exact c0_exact]
   have E:=D6Direct568Checks.direct568_all 11 0 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 0 D6Direct568Data.r11 D6Direct568Data.c0 D6Direct568Data.r11_exact D6Direct568Data.c0_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 1 r11 c1 r11_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 11 2 r11 c2 r11_exact c2_exact]
   have E:=D6Direct568Checks.direct568_all 11 2 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 2 D6Direct568Data.r11 D6Direct568Data.c2 D6Direct568Data.r11_exact D6Direct568Data.c2_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 3 r11 c3 r11_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 11 4 r11 c4 r11_exact c4_exact]
   have E:=D6Direct568Checks.direct568_all 11 4 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 4 D6Direct568Data.r11 D6Direct568Data.c4 D6Direct568Data.r11_exact D6Direct568Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 5 r11 c5 r11_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 11 6 r11 c6 r11_exact c6_exact]
   have E:=D6Direct568Checks.direct568_all 11 6 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 6 D6Direct568Data.r11 D6Direct568Data.c6 D6Direct568Data.r11_exact D6Direct568Data.c6_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 7 r11 c7 r11_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 11 8 r11 c8 r11_exact c8_exact]
   have E:=D6Direct568Checks.direct568_all 11 8 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 8 D6Direct568Data.r11 D6Direct568Data.c8 D6Direct568Data.r11_exact D6Direct568Data.c8_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 9 r11 c9 r11_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 11 10 r11 c10 r11_exact c10_exact]
   have E:=D6Direct568Checks.direct568_all 11 10 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 10 D6Direct568Data.r11 D6Direct568Data.c10 D6Direct568Data.r11_exact D6Direct568Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 11 r11 c11 r11_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 11 12 r11 c12 r11_exact c12_exact]
   have E:=D6Direct568Checks.direct568_all 11 12 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 12 D6Direct568Data.r11 D6Direct568Data.c12 D6Direct568Data.r11_exact D6Direct568Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 13 r11 c13 r11_exact c13_exact]
   have E:=D6Direct568Checks.direct568_all 11 13 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 13 D6Direct568Data.r11 D6Direct568Data.c13 D6Direct568Data.r11_exact D6Direct568Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 14 r11 c14 r11_exact c14_exact]
   have E:=D6Direct568Checks.direct568_all 11 14 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 14 D6Direct568Data.r11 D6Direct568Data.c14 D6Direct568Data.r11_exact D6Direct568Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 15 r11 c15 r11_exact c15_exact]
   have E:=D6Direct568Checks.direct568_all 11 15 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 15 D6Direct568Data.r11 D6Direct568Data.c15 D6Direct568Data.r11_exact D6Direct568Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 16 r11 c16 r11_exact c16_exact]
   have E:=D6Direct568Checks.direct568_all 11 16 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 16 D6Direct568Data.r11 D6Direct568Data.c16 D6Direct568Data.r11_exact D6Direct568Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 17 r11 c17 r11_exact c17_exact]
   have E:=D6Direct568Checks.direct568_all 11 17 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 17 D6Direct568Data.r11 D6Direct568Data.c17 D6Direct568Data.r11_exact D6Direct568Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 18 r11 c18 r11_exact c18_exact]
   have E:=D6Direct568Checks.direct568_all 11 18 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 18 D6Direct568Data.r11 D6Direct568Data.c18 D6Direct568Data.r11_exact D6Direct568Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 19 r11 c19 r11_exact c19_exact]
   have E:=D6Direct568Checks.direct568_all 11 19 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 19 D6Direct568Data.r11 D6Direct568Data.c19 D6Direct568Data.r11_exact D6Direct568Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 20 r11 c20 r11_exact c20_exact]
   have E:=D6Direct568Checks.direct568_all 11 20 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 20 D6Direct568Data.r11 D6Direct568Data.c20 D6Direct568Data.r11_exact D6Direct568Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 21 r11 c21 r11_exact c21_exact]
   have E:=D6Direct568Checks.direct568_all 11 21 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 21 D6Direct568Data.r11 D6Direct568Data.c21 D6Direct568Data.r11_exact D6Direct568Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 22 r11 c22 r11_exact c22_exact]
   have E:=D6Direct568Checks.direct568_all 11 22 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 22 D6Direct568Data.r11 D6Direct568Data.c22 D6Direct568Data.r11_exact D6Direct568Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 11 23 r11 c23 r11_exact c23_exact]
   have E:=D6Direct568Checks.direct568_all 11 23 (by decide) (by decide)
   rw [D6Direct568Data.residual_slim_eq 11 23 D6Direct568Data.r11 D6Direct568Data.c23 D6Direct568Data.r11_exact D6Direct568Data.c23_exact] at E
   exact E
#print axioms row11
end D6Direct569Proofs
