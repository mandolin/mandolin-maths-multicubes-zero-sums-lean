import RR1296D3ActualDivisorBlockTable
import RR1296D3DisjointDivisorSum
namespace RR1296D3ActualDivisorBlockEquiv
open AlgebraicGeometry Polynomial D3Isolated
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk RR1296D3ActualPointDivisor
open RR1296D3ActualDegreeNineDivisor RR1296D3ActiveCurvePoints RR1296D3AllLabelFixedWitnesses RR1296D3ActualStalkFixedSingle RR1296D3Quartic
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3ActualStalkBlockConditions RR1296D3AllLabelActualStalk RR1296D3WeierDivisorVanish RR1296D3ActualBlockDivisorVanish RR1296D3ActualStalkVanishing
open RR1296D3ActualDivisorBlockTable RR1296D3DisjointDivisorSum RR1296D3ActualWeierstrassGeometry
open scoped BigOperators
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
theorem selected_weier_divisor_iff (u i : K) (hu : u^3=2) (hi : i^2= -1) (g n : ℕ) (hn : n ≤ 1)
    (p : ActualAffine K) (q : InfinityAffine K) :
    (n=1 → weierStalkVanishing u i g p) ↔ divisorStalkVanish p q (weierPointDivisor u i hu hi g n) := by
  rw [←weierPointDivisor_stalk_iff]
  have H : n=0 ∨ n=1 := by omega
  rcases H with rfl|rfl
  · constructor
    · intro _ w hw s hs
      have h := (actual_weier_point u i w s g hu hi (Polynomial.isRoot_of_mem_roots hw) hs).1
      rw [finiteStalkVanish_iff s (s*w) h 0 p]; simp
    · intro _ h; omega
  · simp [weierStalkVanishing]
theorem all_stalk_iff_divisor_blocks (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (p : ActualAffine K) :
    allStalkConditions u i (fixedData u hu).a (fixedData u hu).a' x y b p ↔
    ∀ j : Fin 14, divisorStalkVanish p (normalizedInfinityAffine (rrN b) (normalEquiv p)) (actualDivisorBlocks u i x y b hu hi hg j) := by
  let F := fixedData u hu
  let q := normalizedInfinityAffine (rrN b) (normalEquiv p)
  have H0 := onePoint_finite_iff p q 0 (-u/2) (origin_point_eq u hu) (3*(b.1 0).val)
  have H1 := onePoint_infinity_iff p q (u/2) (infinity_point_eq u hu) (3*(b.1 1).val)
  have H2 := selected_weier_divisor_iff u i hu hi 2 (b.1 2).val (by have H := (b.1 2).isLt; omega) p q
  have H3 := selected_weier_divisor_iff u i hu hi 3 (b.1 3).val (by have H := (b.1 3).isLt; omega) p q
  have H4 := onePoint_finite_iff p q (-1:K) 0 (ramified_point_eq (-1:K) (by norm_num)) (b.2 0).val
  have H5 := onePoint_finite_iff p q F.a 0 (ramified_point_eq F.a (RR1296D3ActualStalkFixedSingle.quadratic_sixth F.a F.hq)) (b.2 1).val
  have H5' := onePoint_finite_iff p q F.a' 0 (ramified_point_eq F.a' (RR1296D3ActualStalkFixedSingle.quadratic_sixth F.a' F.hq')) (b.2 1).val
  have H6 := quarticPointDivisor_stalk_iff u hu b 6 p q
  have H7 := quarticPointDivisor_stalk_iff u hu b 7 p q
  have H8 := onePoint_finite_iff p q (1:K) 0 (ramified_point_eq (1:K) (by norm_num)) (rrL b)
  have HA := fun g => activePointDivisor_stalk_iff x y hg g p q
  change allStalkConditions u i F.a F.a' x y b p ↔ ∀ j, divisorStalkVanish p q (actualDivisorBlocks u i x y b hu hi hg j)
  unfold allStalkConditions
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h5',h6,h7,h8,ha⟩ j
    fin_cases j
    · simpa [actualDivisorBlocks,Int.natCast_mul] using H0.mp h0
    · simpa [actualDivisorBlocks,Int.natCast_mul] using H1.mp h1
    · simpa [actualDivisorBlocks] using H2.mp h2
    · simpa [actualDivisorBlocks] using H3.mp h3
    · simpa [actualDivisorBlocks] using H4.mp h4
    · simpa [actualDivisorBlocks] using H5.mp h5
    · simpa [actualDivisorBlocks] using H5'.mp h5'
    · simpa [actualDivisorBlocks] using H6.mp h6
    · simpa [actualDivisorBlocks] using H7.mp h7
    · simpa [actualDivisorBlocks] using H8.mp h8
    · simpa [actualDivisorBlocks] using (HA 0).mp (ha 0)
    · simpa [actualDivisorBlocks] using (HA 1).mp (ha 1)
    · simpa [actualDivisorBlocks] using (HA 2).mp (ha 2)
    · simpa [actualDivisorBlocks] using (HA 3).mp (ha 3)
  · intro h
    refine ⟨H0.mpr ?_,H1.mpr ?_,H2.mpr ?_,H3.mpr ?_,H4.mpr ?_,H5.mpr ?_,H5'.mpr ?_,H6.mpr ?_,H7.mpr ?_,H8.mpr ?_,fun g => (HA g).mpr ?_⟩
    · simpa [actualDivisorBlocks,Int.natCast_mul] using h 0
    · simpa [actualDivisorBlocks,Int.natCast_mul] using h 1
    · simpa [actualDivisorBlocks] using h 2
    · simpa [actualDivisorBlocks] using h 3
    · simpa [actualDivisorBlocks] using h 4
    · simpa [actualDivisorBlocks] using h 5
    · simpa [actualDivisorBlocks] using h 6
    · simpa [actualDivisorBlocks] using h 7
    · simpa [actualDivisorBlocks] using h 8
    · simpa [actualDivisorBlocks] using h 9
    · fin_cases g
      · simpa [actualDivisorBlocks] using h 10
      · simpa [actualDivisorBlocks] using h 11
      · simpa [actualDivisorBlocks] using h 12
      · simpa [actualDivisorBlocks] using h 13
theorem all_stalk_iff_effective_divisor (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y)
    (hdis : actualDivisorBlocksDisjoint u i x y b hu hi hg) (p : ActualAffine K) :
    allStalkConditions u i (fixedData u hu).a (fixedData u hu).a' x y b p ↔
    divisorStalkVanish p (normalizedInfinityAffine (rrN b) (normalEquiv p)) (actualEffectiveDivisor u i x y b hu hi hg) := by
  rw [←actualDivisorBlocks_sum u i x y b hu hi hg]
  have H := disjoint_divisor_sum_iff p (normalizedInfinityAffine (rrN b) (normalEquiv p)) Finset.univ
    (actualDivisorBlocks u i x y b hu hi hg) (fun j _ k _ hj => hdis j k hj)
  simp only [Finset.mem_univ,true_implies] at H
  exact (all_stalk_iff_divisor_blocks u i x y b hu hi hg p).trans H.symm
#print axioms all_stalk_iff_divisor_blocks
#print axioms all_stalk_iff_effective_divisor
end RR1296D3ActualDivisorBlockEquiv
