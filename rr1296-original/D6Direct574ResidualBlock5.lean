import D6Direct574Data
import D6Direct572All
import D6Direct573All
namespace D6Direct574Proofs
open D6Direct574Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row15 (k:Nat)(hk:k<24):residual 15 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 15 0 r15 c0 r15_exact c0_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 1 r15 c1 r15_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 2 r15 c2 r15_exact c2_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 3 r15 c3 r15_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 4 r15 c4 r15_exact c4_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 5 r15 c5 r15_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 6 r15 c6 r15_exact c6_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 7 r15 c7 r15_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 8 r15 c8 r15_exact c8_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 9 r15 c9 r15_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 10 r15 c10 r15_exact c10_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 11 r15 c11 r15_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 12 r15 c12 r15_exact c12_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 13 r15 c13 r15_exact c13_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 14 r15 c14 r15_exact c14_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 15 r15 c15 r15_exact c15_exact]
   have E:=D6Direct573Checks.direct573_all 14 15 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 14 15 D6Direct573Data.r14 D6Direct573Data.c15 D6Direct573Data.r14_exact D6Direct573Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 15 16 r15 c16 r15_exact c16_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 17 r15 c17 r15_exact c17_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 18 r15 c18 r15_exact c18_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 19 r15 c19 r15_exact c19_exact]
   have E:=D6Direct573Checks.direct573_all 14 19 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 14 19 D6Direct573Data.r14 D6Direct573Data.c19 D6Direct573Data.r14_exact D6Direct573Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 15 20 r15 c20 r15_exact c20_exact]
   have E:=D6Direct573Checks.direct573_all 14 20 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 14 20 D6Direct573Data.r14 D6Direct573Data.c20 D6Direct573Data.r14_exact D6Direct573Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 15 21 r15 c21 r15_exact c21_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 22 r15 c22 r15_exact c22_exact]
   decide +kernel
 · rw [h,residual_slim_eq 15 23 r15 c23 r15_exact c23_exact]
   decide +kernel
#print axioms row15
theorem row16 (k:Nat)(hk:k<24):residual 16 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 16 0 r16 c0 r16_exact c0_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 1 r16 c1 r16_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 2 r16 c2 r16_exact c2_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 3 r16 c3 r16_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 4 r16 c4 r16_exact c4_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 5 r16 c5 r16_exact c5_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 6 r16 c6 r16_exact c6_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 7 r16 c7 r16_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 8 r16 c8 r16_exact c8_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 9 r16 c9 r16_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 10 r16 c10 r16_exact c10_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 11 r16 c11 r16_exact c11_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 12 r16 c12 r16_exact c12_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 13 r16 c13 r16_exact c13_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 14 r16 c14 r16_exact c14_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 15 r16 c15 r16_exact c15_exact]
   have E:=D6Direct573Checks.direct573_all 15 15 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 15 15 D6Direct573Data.r15 D6Direct573Data.c15 D6Direct573Data.r15_exact D6Direct573Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 16 16 r16 c16 r16_exact c16_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 17 r16 c17 r16_exact c17_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 18 r16 c18 r16_exact c18_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 19 r16 c19 r16_exact c19_exact]
   have E:=D6Direct573Checks.direct573_all 15 19 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 15 19 D6Direct573Data.r15 D6Direct573Data.c19 D6Direct573Data.r15_exact D6Direct573Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 16 20 r16 c20 r16_exact c20_exact]
   have E:=D6Direct573Checks.direct573_all 15 20 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 15 20 D6Direct573Data.r15 D6Direct573Data.c20 D6Direct573Data.r15_exact D6Direct573Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 16 21 r16 c21 r16_exact c21_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 22 r16 c22 r16_exact c22_exact]
   decide +kernel
 · rw [h,residual_slim_eq 16 23 r16 c23 r16_exact c23_exact]
   decide +kernel
#print axioms row16
theorem row17 (k:Nat)(hk:k<24):residual 17 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 17 0 r17 c0 r17_exact c0_exact]
   decide +kernel
 · rw [h,residual_slim_eq 17 1 r17 c1 r17_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 17 2 r17 c2 r17_exact c2_exact]
   decide +kernel
 · rw [h,residual_slim_eq 17 3 r17 c3 r17_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 17 4 r17 c4 r17_exact c4_exact]
   have E:=D6Direct572Checks.direct572_all 16 4 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 16 4 D6Direct572Data.r16 D6Direct572Data.c4 D6Direct572Data.r16_exact D6Direct572Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 5 r17 c5 r17_exact c5_exact]
   have E:=D6Direct572Checks.direct572_all 16 5 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 16 5 D6Direct572Data.r16 D6Direct572Data.c5 D6Direct572Data.r16_exact D6Direct572Data.c5_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 6 r17 c6 r17_exact c6_exact]
   decide +kernel
 · rw [h,residual_slim_eq 17 7 r17 c7 r17_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 17 8 r17 c8 r17_exact c8_exact]
   decide +kernel
 · rw [h,residual_slim_eq 17 9 r17 c9 r17_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 17 10 r17 c10 r17_exact c10_exact]
   have E:=D6Direct572Checks.direct572_all 16 10 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 16 10 D6Direct572Data.r16 D6Direct572Data.c10 D6Direct572Data.r16_exact D6Direct572Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 11 r17 c11 r17_exact c11_exact]
   have E:=D6Direct572Checks.direct572_all 16 11 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 16 11 D6Direct572Data.r16 D6Direct572Data.c11 D6Direct572Data.r16_exact D6Direct572Data.c11_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 12 r17 c12 r17_exact c12_exact]
   have E:=D6Direct572Checks.direct572_all 16 12 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 16 12 D6Direct572Data.r16 D6Direct572Data.c12 D6Direct572Data.r16_exact D6Direct572Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 13 r17 c13 r17_exact c13_exact]
   have E:=D6Direct572Checks.direct572_all 16 13 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 16 13 D6Direct572Data.r16 D6Direct572Data.c13 D6Direct572Data.r16_exact D6Direct572Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 14 r17 c14 r17_exact c14_exact]
   have E:=D6Direct572Checks.direct572_all 16 14 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 16 14 D6Direct572Data.r16 D6Direct572Data.c14 D6Direct572Data.r16_exact D6Direct572Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 15 r17 c15 r17_exact c15_exact]
   have E:=D6Direct573Checks.direct573_all 16 15 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 16 15 D6Direct573Data.r16 D6Direct573Data.c15 D6Direct573Data.r16_exact D6Direct573Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 16 r17 c16 r17_exact c16_exact]
   have E:=D6Direct572Checks.direct572_all 16 16 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 16 16 D6Direct572Data.r16 D6Direct572Data.c16 D6Direct572Data.r16_exact D6Direct572Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 17 r17 c17 r17_exact c17_exact]
   have E:=D6Direct572Checks.direct572_all 16 17 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 16 17 D6Direct572Data.r16 D6Direct572Data.c17 D6Direct572Data.r16_exact D6Direct572Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 18 r17 c18 r17_exact c18_exact]
   have E:=D6Direct572Checks.direct572_all 16 18 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 16 18 D6Direct572Data.r16 D6Direct572Data.c18 D6Direct572Data.r16_exact D6Direct572Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 19 r17 c19 r17_exact c19_exact]
   have E:=D6Direct573Checks.direct573_all 16 19 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 16 19 D6Direct573Data.r16 D6Direct573Data.c19 D6Direct573Data.r16_exact D6Direct573Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 20 r17 c20 r17_exact c20_exact]
   have E:=D6Direct573Checks.direct573_all 16 20 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 16 20 D6Direct573Data.r16 D6Direct573Data.c20 D6Direct573Data.r16_exact D6Direct573Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 21 r17 c21 r17_exact c21_exact]
   have E:=D6Direct572Checks.direct572_all 16 21 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 16 21 D6Direct572Data.r16 D6Direct572Data.c21 D6Direct572Data.r16_exact D6Direct572Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 22 r17 c22 r17_exact c22_exact]
   have E:=D6Direct572Checks.direct572_all 16 22 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 16 22 D6Direct572Data.r16 D6Direct572Data.c22 D6Direct572Data.r16_exact D6Direct572Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 17 23 r17 c23 r17_exact c23_exact]
   have E:=D6Direct572Checks.direct572_all 16 23 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 16 23 D6Direct572Data.r16 D6Direct572Data.c23 D6Direct572Data.r16_exact D6Direct572Data.c23_exact] at E
   exact E
#print axioms row17
end D6Direct574Proofs
