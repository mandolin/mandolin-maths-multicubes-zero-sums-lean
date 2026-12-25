import D6Direct574Data
import D6Direct572All
import D6Direct573All
namespace D6Direct574Proofs
open D6Direct574Data D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem row12 (k:Nat)(hk:k<24):residual 12 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 12 0 r12 c0 r12_exact c0_exact]
   decide +kernel
 · rw [h,residual_slim_eq 12 1 r12 c1 r12_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 12 2 r12 c2 r12_exact c2_exact]
   decide +kernel
 · rw [h,residual_slim_eq 12 3 r12 c3 r12_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 12 4 r12 c4 r12_exact c4_exact]
   have E:=D6Direct572Checks.direct572_all 12 4 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 4 D6Direct572Data.r12 D6Direct572Data.c4 D6Direct572Data.r12_exact D6Direct572Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 5 r12 c5 r12_exact c5_exact]
   have E:=D6Direct572Checks.direct572_all 12 5 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 5 D6Direct572Data.r12 D6Direct572Data.c5 D6Direct572Data.r12_exact D6Direct572Data.c5_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 6 r12 c6 r12_exact c6_exact]
   decide +kernel
 · rw [h,residual_slim_eq 12 7 r12 c7 r12_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 12 8 r12 c8 r12_exact c8_exact]
   decide +kernel
 · rw [h,residual_slim_eq 12 9 r12 c9 r12_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 12 10 r12 c10 r12_exact c10_exact]
   have E:=D6Direct572Checks.direct572_all 12 10 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 10 D6Direct572Data.r12 D6Direct572Data.c10 D6Direct572Data.r12_exact D6Direct572Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 11 r12 c11 r12_exact c11_exact]
   have E:=D6Direct572Checks.direct572_all 12 11 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 11 D6Direct572Data.r12 D6Direct572Data.c11 D6Direct572Data.r12_exact D6Direct572Data.c11_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 12 r12 c12 r12_exact c12_exact]
   have E:=D6Direct572Checks.direct572_all 12 12 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 12 D6Direct572Data.r12 D6Direct572Data.c12 D6Direct572Data.r12_exact D6Direct572Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 13 r12 c13 r12_exact c13_exact]
   have E:=D6Direct572Checks.direct572_all 12 13 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 13 D6Direct572Data.r12 D6Direct572Data.c13 D6Direct572Data.r12_exact D6Direct572Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 14 r12 c14 r12_exact c14_exact]
   have E:=D6Direct572Checks.direct572_all 12 14 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 14 D6Direct572Data.r12 D6Direct572Data.c14 D6Direct572Data.r12_exact D6Direct572Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 15 r12 c15 r12_exact c15_exact]
   have E:=D6Direct572Checks.direct572_all 12 15 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 15 D6Direct572Data.r12 D6Direct572Data.c15 D6Direct572Data.r12_exact D6Direct572Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 16 r12 c16 r12_exact c16_exact]
   have E:=D6Direct572Checks.direct572_all 12 16 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 16 D6Direct572Data.r12 D6Direct572Data.c16 D6Direct572Data.r12_exact D6Direct572Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 17 r12 c17 r12_exact c17_exact]
   have E:=D6Direct572Checks.direct572_all 12 17 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 17 D6Direct572Data.r12 D6Direct572Data.c17 D6Direct572Data.r12_exact D6Direct572Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 18 r12 c18 r12_exact c18_exact]
   have E:=D6Direct572Checks.direct572_all 12 18 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 18 D6Direct572Data.r12 D6Direct572Data.c18 D6Direct572Data.r12_exact D6Direct572Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 19 r12 c19 r12_exact c19_exact]
   have E:=D6Direct572Checks.direct572_all 12 19 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 19 D6Direct572Data.r12 D6Direct572Data.c19 D6Direct572Data.r12_exact D6Direct572Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 20 r12 c20 r12_exact c20_exact]
   have E:=D6Direct572Checks.direct572_all 12 20 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 20 D6Direct572Data.r12 D6Direct572Data.c20 D6Direct572Data.r12_exact D6Direct572Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 21 r12 c21 r12_exact c21_exact]
   have E:=D6Direct572Checks.direct572_all 12 21 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 21 D6Direct572Data.r12 D6Direct572Data.c21 D6Direct572Data.r12_exact D6Direct572Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 22 r12 c22 r12_exact c22_exact]
   have E:=D6Direct572Checks.direct572_all 12 22 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 22 D6Direct572Data.r12 D6Direct572Data.c22 D6Direct572Data.r12_exact D6Direct572Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 12 23 r12 c23 r12_exact c23_exact]
   have E:=D6Direct572Checks.direct572_all 12 23 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 12 23 D6Direct572Data.r12 D6Direct572Data.c23 D6Direct572Data.r12_exact D6Direct572Data.c23_exact] at E
   exact E
#print axioms row12
theorem row13 (k:Nat)(hk:k<24):residual 13 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 13 0 r13 c0 r13_exact c0_exact]
   decide +kernel
 · rw [h,residual_slim_eq 13 1 r13 c1 r13_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 13 2 r13 c2 r13_exact c2_exact]
   decide +kernel
 · rw [h,residual_slim_eq 13 3 r13 c3 r13_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 13 4 r13 c4 r13_exact c4_exact]
   have E:=D6Direct572Checks.direct572_all 14 4 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 14 4 D6Direct572Data.r14 D6Direct572Data.c4 D6Direct572Data.r14_exact D6Direct572Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 5 r13 c5 r13_exact c5_exact]
   have E:=D6Direct572Checks.direct572_all 14 5 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 14 5 D6Direct572Data.r14 D6Direct572Data.c5 D6Direct572Data.r14_exact D6Direct572Data.c5_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 6 r13 c6 r13_exact c6_exact]
   decide +kernel
 · rw [h,residual_slim_eq 13 7 r13 c7 r13_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 13 8 r13 c8 r13_exact c8_exact]
   decide +kernel
 · rw [h,residual_slim_eq 13 9 r13 c9 r13_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 13 10 r13 c10 r13_exact c10_exact]
   have E:=D6Direct572Checks.direct572_all 14 10 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 14 10 D6Direct572Data.r14 D6Direct572Data.c10 D6Direct572Data.r14_exact D6Direct572Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 11 r13 c11 r13_exact c11_exact]
   have E:=D6Direct572Checks.direct572_all 14 11 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 14 11 D6Direct572Data.r14 D6Direct572Data.c11 D6Direct572Data.r14_exact D6Direct572Data.c11_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 12 r13 c12 r13_exact c12_exact]
   have E:=D6Direct572Checks.direct572_all 14 12 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 14 12 D6Direct572Data.r14 D6Direct572Data.c12 D6Direct572Data.r14_exact D6Direct572Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 13 r13 c13 r13_exact c13_exact]
   have E:=D6Direct572Checks.direct572_all 14 13 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 14 13 D6Direct572Data.r14 D6Direct572Data.c13 D6Direct572Data.r14_exact D6Direct572Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 14 r13 c14 r13_exact c14_exact]
   have E:=D6Direct572Checks.direct572_all 14 14 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 14 14 D6Direct572Data.r14 D6Direct572Data.c14 D6Direct572Data.r14_exact D6Direct572Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 15 r13 c15 r13_exact c15_exact]
   have E:=D6Direct573Checks.direct573_all 12 15 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 12 15 D6Direct573Data.r12 D6Direct573Data.c15 D6Direct573Data.r12_exact D6Direct573Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 16 r13 c16 r13_exact c16_exact]
   have E:=D6Direct572Checks.direct572_all 14 16 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 14 16 D6Direct572Data.r14 D6Direct572Data.c16 D6Direct572Data.r14_exact D6Direct572Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 17 r13 c17 r13_exact c17_exact]
   have E:=D6Direct572Checks.direct572_all 14 17 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 14 17 D6Direct572Data.r14 D6Direct572Data.c17 D6Direct572Data.r14_exact D6Direct572Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 18 r13 c18 r13_exact c18_exact]
   have E:=D6Direct572Checks.direct572_all 14 18 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 14 18 D6Direct572Data.r14 D6Direct572Data.c18 D6Direct572Data.r14_exact D6Direct572Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 19 r13 c19 r13_exact c19_exact]
   have E:=D6Direct573Checks.direct573_all 12 19 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 12 19 D6Direct573Data.r12 D6Direct573Data.c19 D6Direct573Data.r12_exact D6Direct573Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 20 r13 c20 r13_exact c20_exact]
   have E:=D6Direct573Checks.direct573_all 12 20 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 12 20 D6Direct573Data.r12 D6Direct573Data.c20 D6Direct573Data.r12_exact D6Direct573Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 21 r13 c21 r13_exact c21_exact]
   have E:=D6Direct572Checks.direct572_all 14 21 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 14 21 D6Direct572Data.r14 D6Direct572Data.c21 D6Direct572Data.r14_exact D6Direct572Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 22 r13 c22 r13_exact c22_exact]
   have E:=D6Direct572Checks.direct572_all 14 22 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 14 22 D6Direct572Data.r14 D6Direct572Data.c22 D6Direct572Data.r14_exact D6Direct572Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 13 23 r13 c23 r13_exact c23_exact]
   have E:=D6Direct572Checks.direct572_all 14 23 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 14 23 D6Direct572Data.r14 D6Direct572Data.c23 D6Direct572Data.r14_exact D6Direct572Data.c23_exact] at E
   exact E
#print axioms row13
theorem row14 (k:Nat)(hk:k<24):residual 14 k=zero6:=by
 have h:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23:=by omega
 rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h,residual_slim_eq 14 0 r14 c0 r14_exact c0_exact]
   decide +kernel
 · rw [h,residual_slim_eq 14 1 r14 c1 r14_exact c1_exact]
   decide +kernel
 · rw [h,residual_slim_eq 14 2 r14 c2 r14_exact c2_exact]
   decide +kernel
 · rw [h,residual_slim_eq 14 3 r14 c3 r14_exact c3_exact]
   decide +kernel
 · rw [h,residual_slim_eq 14 4 r14 c4 r14_exact c4_exact]
   have E:=D6Direct572Checks.direct572_all 15 4 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 15 4 D6Direct572Data.r15 D6Direct572Data.c4 D6Direct572Data.r15_exact D6Direct572Data.c4_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 5 r14 c5 r14_exact c5_exact]
   have E:=D6Direct572Checks.direct572_all 15 5 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 15 5 D6Direct572Data.r15 D6Direct572Data.c5 D6Direct572Data.r15_exact D6Direct572Data.c5_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 6 r14 c6 r14_exact c6_exact]
   decide +kernel
 · rw [h,residual_slim_eq 14 7 r14 c7 r14_exact c7_exact]
   decide +kernel
 · rw [h,residual_slim_eq 14 8 r14 c8 r14_exact c8_exact]
   decide +kernel
 · rw [h,residual_slim_eq 14 9 r14 c9 r14_exact c9_exact]
   decide +kernel
 · rw [h,residual_slim_eq 14 10 r14 c10 r14_exact c10_exact]
   have E:=D6Direct572Checks.direct572_all 15 10 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 15 10 D6Direct572Data.r15 D6Direct572Data.c10 D6Direct572Data.r15_exact D6Direct572Data.c10_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 11 r14 c11 r14_exact c11_exact]
   have E:=D6Direct572Checks.direct572_all 15 11 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 15 11 D6Direct572Data.r15 D6Direct572Data.c11 D6Direct572Data.r15_exact D6Direct572Data.c11_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 12 r14 c12 r14_exact c12_exact]
   have E:=D6Direct572Checks.direct572_all 15 12 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 15 12 D6Direct572Data.r15 D6Direct572Data.c12 D6Direct572Data.r15_exact D6Direct572Data.c12_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 13 r14 c13 r14_exact c13_exact]
   have E:=D6Direct572Checks.direct572_all 15 13 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 15 13 D6Direct572Data.r15 D6Direct572Data.c13 D6Direct572Data.r15_exact D6Direct572Data.c13_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 14 r14 c14 r14_exact c14_exact]
   have E:=D6Direct572Checks.direct572_all 15 14 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 15 14 D6Direct572Data.r15 D6Direct572Data.c14 D6Direct572Data.r15_exact D6Direct572Data.c14_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 15 r14 c15 r14_exact c15_exact]
   have E:=D6Direct573Checks.direct573_all 13 15 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 13 15 D6Direct573Data.r13 D6Direct573Data.c15 D6Direct573Data.r13_exact D6Direct573Data.c15_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 16 r14 c16 r14_exact c16_exact]
   have E:=D6Direct572Checks.direct572_all 15 16 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 15 16 D6Direct572Data.r15 D6Direct572Data.c16 D6Direct572Data.r15_exact D6Direct572Data.c16_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 17 r14 c17 r14_exact c17_exact]
   have E:=D6Direct572Checks.direct572_all 15 17 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 15 17 D6Direct572Data.r15 D6Direct572Data.c17 D6Direct572Data.r15_exact D6Direct572Data.c17_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 18 r14 c18 r14_exact c18_exact]
   have E:=D6Direct572Checks.direct572_all 15 18 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 15 18 D6Direct572Data.r15 D6Direct572Data.c18 D6Direct572Data.r15_exact D6Direct572Data.c18_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 19 r14 c19 r14_exact c19_exact]
   have E:=D6Direct573Checks.direct573_all 13 19 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 13 19 D6Direct573Data.r13 D6Direct573Data.c19 D6Direct573Data.r13_exact D6Direct573Data.c19_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 20 r14 c20 r14_exact c20_exact]
   have E:=D6Direct573Checks.direct573_all 13 20 (by decide) (by decide)
   rw [D6Direct573Data.residual_slim_eq 13 20 D6Direct573Data.r13 D6Direct573Data.c20 D6Direct573Data.r13_exact D6Direct573Data.c20_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 21 r14 c21 r14_exact c21_exact]
   have E:=D6Direct572Checks.direct572_all 15 21 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 15 21 D6Direct572Data.r15 D6Direct572Data.c21 D6Direct572Data.r15_exact D6Direct572Data.c21_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 22 r14 c22 r14_exact c22_exact]
   have E:=D6Direct572Checks.direct572_all 15 22 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 15 22 D6Direct572Data.r15 D6Direct572Data.c22 D6Direct572Data.r15_exact D6Direct572Data.c22_exact] at E
   exact E
 · rw [h,residual_slim_eq 14 23 r14 c23 r14_exact c23_exact]
   have E:=D6Direct572Checks.direct572_all 15 23 (by decide) (by decide)
   rw [D6Direct572Data.residual_slim_eq 15 23 D6Direct572Data.r15 D6Direct572Data.c23 D6Direct572Data.r15_exact D6Direct572Data.c23_exact] at E
   exact E
#print axioms row14
end D6Direct574Proofs
