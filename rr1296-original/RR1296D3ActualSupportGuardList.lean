import RR1296D3ActualFixedBlockDisjoint
import RR1296D3QuarticResultantGuards
namespace RR1296D3ActualSupportGuardList
open AlgebraicGeometry Polynomial Multicubes
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk RR1296D3ActualPointDivisor
open RR1296D3ActualSupportExtract RR1296D3ActualNumericalPointInjective RR1296D3ActualInfinityDisjoint
open RR1296D3ActualDegreeNineDivisor RR1296D3ActualDivisorBlockTable RR1296D3AllLabelFixedWitnesses
open RR1296D3ActiveCurvePoints RR1296D3ActiveSupportConditions RR1296D3FixedSupportAvoidance RR1296D3Bridge RR1296D3ActualActiveBlockDisjoint RR1296D3ActualFixedBlockDisjoint
open RR1296D3PolynomialSupportGuards RR1296D3QuarticResultantGuards
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
set_option maxHeartbeats 4000000
theorem quadratic_distinct_constants (a : K) (h : a^2+a+1=0) : a≠0 ∧ a≠1 ∧ a≠ -1 := by
  constructor
  · intro e; rw [e] at h; norm_num at h
  · constructor <;> intro e <;> rw [e] at h <;> norm_num at h
theorem actual_support_guard_table (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y)
    (hx0 : x 0≠0) (hx1 : x 1≠0) (hs : supportConditions y) (hb : branchAvoid y)
    (hcop : ∀ g : Fin 4, ∀ q : ℕ, q=6 ∨ q=7 → IsCoprime (rrVariableDivisor y g) (quarticD u q)) :
    actualDivisorBlocksDisjoint u i x y b hu hi hg := by
  let F := fixedData u hu
  have ha := quadratic_distinct_constants F.a F.hq
  have ha' := quadratic_distinct_constants F.a' F.hq'
  have hA : F.a^6=1 := RR1296D3ActualStalkFixedSingle.quadratic_sixth F.a F.hq
  have hA' : F.a'^6=1 := RR1296D3ActualStalkFixedSingle.quadratic_sixth F.a' F.hq'
  let blocks : List (↥(actualCurve K) →₀ ℤ) :=
    [pointDiv (fChart K (finitePoint 0 (-u/2) (origin_point_eq u hu))) (3*(b.1 0).val : ℤ),
    pointDiv (iChart K (infinityPoint (u/2) (infinity_point_eq u hu))) (3*(b.1 1).val : ℤ),
    weierPointDivisor u i hu hi 2 (b.1 2).val, weierPointDivisor u i hu hi 3 (b.1 3).val,
    pointDiv (fChart K (finitePoint (-1:K) 0 (ramified_point_eq (-1:K) (by norm_num)))) (b.2 0).val,
    pointDiv (fChart K (finitePoint F.a 0 (ramified_point_eq F.a hA))) (b.2 1).val,
    pointDiv (fChart K (finitePoint F.a' 0 (ramified_point_eq F.a' hA'))) (b.2 1).val,
    quarticPointDivisor u hu 6 (RR1296D3Quartic.qOrder b 6), quarticPointDivisor u hu 7 (RR1296D3Quartic.qOrder b 7),
    pointDiv (fChart K (finitePoint (1:K) 0 (ramified_point_eq (1:K) (by norm_num)))) (rrL b),
    activePointDivisor x y hg 0,activePointDivisor x y hg 1,activePointDivisor x y hg 2,activePointDivisor x y hg 3]
  have H : blocks.Pairwise supportDisjoint := by
    simp only [blocks,List.pairwise_cons,List.mem_cons,forall_eq_or_imp,List.not_mem_nil,false_implies,implies_true,and_true,List.Pairwise.nil]
    repeat' constructor
    · apply singleton_disjoint
      intro H
      exact actual_infinity_not_finite _ _ ⟨_,H⟩
    · exact supportDisjoint_symm (weier_finite_fixed_disjoint u i hu hi 2 _ _ _ _ _ (Or.inl rfl))
    · exact supportDisjoint_symm (weier_finite_fixed_disjoint u i hu hi 3 _ _ _ _ _ (Or.inl rfl))
    · apply singleton_disjoint
      intro H
      have E := (actual_finite_coords H).1
      norm_num at E
    · apply singleton_disjoint
      intro H
      have E := (actual_finite_coords H).1
      exact ha.1 E.symm
    · apply singleton_disjoint
      intro H
      have E := (actual_finite_coords H).1
      exact ha'.1 E.symm
    · exact supportDisjoint_symm (quartic_finite_fixed_disjoint u hu 6 _ _ _ _ _ (Or.inl rfl))
    · exact supportDisjoint_symm (quartic_finite_fixed_disjoint u hu 7 _ _ _ _ _ (Or.inl rfl))
    · apply singleton_disjoint
      intro H
      have E := (actual_finite_coords H).1
      norm_num at E
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 0 _ _ _ (Or.inl rfl) _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 1 _ _ _ (Or.inl rfl) _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 2 _ _ _ (Or.inl rfl) _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 3 _ _ _ (Or.inl rfl) _)
    · exact supportDisjoint_symm (weier_infinity_disjoint u i hu hi 2 _ _ _ _)
    · exact supportDisjoint_symm (weier_infinity_disjoint u i hu hi 3 _ _ _ _)
    · apply singleton_disjoint
      intro H
      exact actual_infinity_not_finite _ _ ⟨_,H.symm⟩
    · apply singleton_disjoint
      intro H
      exact actual_infinity_not_finite _ _ ⟨_,H.symm⟩
    · apply singleton_disjoint
      intro H
      exact actual_infinity_not_finite _ _ ⟨_,H.symm⟩
    · exact supportDisjoint_symm (quartic_infinity_disjoint u hu 6 _ _ _ _)
    · exact supportDisjoint_symm (quartic_infinity_disjoint u hu 7 _ _ _ _)
    · apply singleton_disjoint
      intro H
      exact actual_infinity_not_finite _ _ ⟨_,H.symm⟩
    · exact supportDisjoint_symm (active_infinity_disjoint x y hg 0 _ _ _)
    · exact supportDisjoint_symm (active_infinity_disjoint x y hg 1 _ _ _)
    · exact supportDisjoint_symm (active_infinity_disjoint x y hg 2 _ _ _)
    · exact supportDisjoint_symm (active_infinity_disjoint x y hg 3 _ _ _)
    · exact weier_weier_disjoint u i hu hi _ _
    · exact weier_finite_fixed_disjoint u i hu hi 2 _ _ _ _ _ (Or.inr (by norm_num))
    · exact weier_finite_fixed_disjoint u i hu hi 2 _ _ _ _ _ (Or.inr hA)
    · exact weier_finite_fixed_disjoint u i hu hi 2 _ _ _ _ _ (Or.inr hA')
    · exact supportDisjoint_symm (quartic_weier_disjoint u i hu hi 6 2 (by decide) _ _)
    · exact supportDisjoint_symm (quartic_weier_disjoint u i hu hi 7 2 (by decide) _ _)
    · exact weier_finite_fixed_disjoint u i hu hi 2 _ _ _ _ _ (Or.inr (by norm_num))
    · exact supportDisjoint_symm (active_weier_disjoint x y hg hb u i hu hi 0 2 _)
    · exact supportDisjoint_symm (active_weier_disjoint x y hg hb u i hu hi 1 2 _)
    · exact supportDisjoint_symm (active_weier_disjoint x y hg hb u i hu hi 2 2 _)
    · exact supportDisjoint_symm (active_weier_disjoint x y hg hb u i hu hi 3 2 _)
    · exact weier_finite_fixed_disjoint u i hu hi 3 _ _ _ _ _ (Or.inr (by norm_num))
    · exact weier_finite_fixed_disjoint u i hu hi 3 _ _ _ _ _ (Or.inr hA)
    · exact weier_finite_fixed_disjoint u i hu hi 3 _ _ _ _ _ (Or.inr hA')
    · exact supportDisjoint_symm (quartic_weier_disjoint u i hu hi 6 3 (by decide) _ _)
    · exact supportDisjoint_symm (quartic_weier_disjoint u i hu hi 7 3 (by decide) _ _)
    · exact weier_finite_fixed_disjoint u i hu hi 3 _ _ _ _ _ (Or.inr (by norm_num))
    · exact supportDisjoint_symm (active_weier_disjoint x y hg hb u i hu hi 0 3 _)
    · exact supportDisjoint_symm (active_weier_disjoint x y hg hb u i hu hi 1 3 _)
    · exact supportDisjoint_symm (active_weier_disjoint x y hg hb u i hu hi 2 3 _)
    · exact supportDisjoint_symm (active_weier_disjoint x y hg hb u i hu hi 3 3 _)
    · apply singleton_disjoint
      intro H
      have E := (actual_finite_coords H).1
      exact ha.2.2 E.symm
    · apply singleton_disjoint
      intro H
      have E := (actual_finite_coords H).1
      exact ha'.2.2 E.symm
    · exact supportDisjoint_symm (quartic_finite_fixed_disjoint u hu 6 _ _ _ _ _ (Or.inr (by norm_num)))
    · exact supportDisjoint_symm (quartic_finite_fixed_disjoint u hu 7 _ _ _ _ _ (Or.inr (by norm_num)))
    · apply singleton_disjoint
      intro H
      have E := (actual_finite_coords H).1
      norm_num at E
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 0 _ _ _ (Or.inr (by norm_num)) _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 1 _ _ _ (Or.inr (by norm_num)) _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 2 _ _ _ (Or.inr (by norm_num)) _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 3 _ _ _ (Or.inr (by norm_num)) _)
    · apply singleton_disjoint
      intro H
      have E := (actual_finite_coords H).1
      exact F.hne E
    · exact supportDisjoint_symm (quartic_finite_fixed_disjoint u hu 6 _ _ _ _ _ (Or.inr hA))
    · exact supportDisjoint_symm (quartic_finite_fixed_disjoint u hu 7 _ _ _ _ _ (Or.inr hA))
    · apply singleton_disjoint
      intro H
      have E := (actual_finite_coords H).1
      exact ha.2.1 E
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 0 _ _ _ (Or.inr hA) _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 1 _ _ _ (Or.inr hA) _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 2 _ _ _ (Or.inr hA) _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 3 _ _ _ (Or.inr hA) _)
    · exact supportDisjoint_symm (quartic_finite_fixed_disjoint u hu 6 _ _ _ _ _ (Or.inr hA'))
    · exact supportDisjoint_symm (quartic_finite_fixed_disjoint u hu 7 _ _ _ _ _ (Or.inr hA'))
    · apply singleton_disjoint
      intro H
      have E := (actual_finite_coords H).1
      exact ha'.2.1 E
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 0 _ _ _ (Or.inr hA') _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 1 _ _ _ (Or.inr hA') _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 2 _ _ _ (Or.inr hA') _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 3 _ _ _ (Or.inr hA') _)
    · exact quartic_quartic_disjoint u hu _ _
    · exact quartic_finite_fixed_disjoint u hu 6 _ _ _ _ _ (Or.inr (by norm_num))
    · exact supportDisjoint_symm (active_quartic_disjoint x y hg u hu 0 6 _ (hcop 0 6 (by decide)))
    · exact supportDisjoint_symm (active_quartic_disjoint x y hg u hu 1 6 _ (hcop 1 6 (by decide)))
    · exact supportDisjoint_symm (active_quartic_disjoint x y hg u hu 2 6 _ (hcop 2 6 (by decide)))
    · exact supportDisjoint_symm (active_quartic_disjoint x y hg u hu 3 6 _ (hcop 3 6 (by decide)))
    · exact quartic_finite_fixed_disjoint u hu 7 _ _ _ _ _ (Or.inr (by norm_num))
    · exact supportDisjoint_symm (active_quartic_disjoint x y hg u hu 0 7 _ (hcop 0 7 (by decide)))
    · exact supportDisjoint_symm (active_quartic_disjoint x y hg u hu 1 7 _ (hcop 1 7 (by decide)))
    · exact supportDisjoint_symm (active_quartic_disjoint x y hg u hu 2 7 _ (hcop 2 7 (by decide)))
    · exact supportDisjoint_symm (active_quartic_disjoint x y hg u hu 3 7 _ (hcop 3 7 (by decide)))
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 0 _ _ _ (Or.inr (by norm_num)) _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 1 _ _ _ (Or.inr (by norm_num)) _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 2 _ _ _ (Or.inr (by norm_num)) _)
    · exact supportDisjoint_symm (active_finite_fixed_disjoint x y hg hx0 hx1 3 _ _ _ (Or.inr (by norm_num)) _)
    · exact active_active_disjoint x y hg hs 0 1 (by decide)
    · exact active_active_disjoint x y hg hs 0 2 (by decide)
    · exact active_active_disjoint x y hg hs 0 3 (by decide)
    · exact active_active_disjoint x y hg hs 1 2 (by decide)
    · exact active_active_disjoint x y hg hs 1 3 (by decide)
    · exact active_active_disjoint x y hg hs 2 3 (by decide)
  have E : List.ofFn (actualDivisorBlocks u i x y b hu hi hg)=blocks := by simp [blocks,actualDivisorBlocks,F,List.ofFn_succ]
  rw [← E] at H
  have HH := List.pairwise_ofFn.mp H
  intro j k hne
  rcases lt_or_gt_of_ne hne with e|e
  · exact HH e
  · exact supportDisjoint_symm (HH e)
#print axioms actual_support_guard_table
end RR1296D3ActualSupportGuardList



