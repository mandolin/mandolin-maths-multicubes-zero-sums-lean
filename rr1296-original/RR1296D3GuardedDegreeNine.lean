import RR1296D3ActualSupportGuardList
import RR1296D3ClearedQuarticGuards
import RR1296D3DegreeNineActualGlobalSections
namespace RR1296D3GuardedDegreeNine
open AlgebraicGeometry Polynomial Multicubes RR1296D2 RR1296D3Bridge RR1296D3Quartic
open RR1296D3ActualSupportGuardList RR1296D3ActualDivisorBlockTable RR1296D3DegreeNineActualGlobalSections RR1296D3ActualTwistedSheaf
open RR1296D3PolynomialSupportGuards RR1296D3ClearedQuarticGuards RR1296D3FullIndependentSupport RR1296D3ActiveCurvePoints
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
structure actualSupportGuards (u : K) (x y : Fin 4 → K) : Prop where
  good : goodParams x y
  hx0 : x 0≠0
  hx1 : x 1≠0
  pairGuards : ∀ g, supportGuard y g≠0
  branch : ∀ g, branchGuard y g≠0
  quartics : ∀ g : Fin 4, ∀ q : ℕ, q=6 ∨ q=7 → clearedQuarticGuard u y g q≠0
theorem guarded_support_disjoint (u i : K) (x y : Fin 4 → K) (b : RRLabel) (hu : u^3=2) (hi : i^2= -1)
    (h : actualSupportGuards u x y) : actualDivisorBlocksDisjoint u i x y b hu hi h.good := by
  have hg := h.good
  obtain ⟨_,_,_,hy,_,hp',_⟩ := hg
  have hp : 2+y 3≠0 := by simpa [add_comm] using hp'
  apply actual_support_guard_table u i x y b hu hi h.good h.hx0 h.hx1 (supportGuard_conditions y hp h.pairGuards) (branchGuard_conditions y h.branch)
  intro g q hq
  exact clearedQuarticGuard_coprime u y g q hy hp (h.quartics g q hq) (actual_quartic_monic_degree u q).1.ne_zero
theorem actual_support_guards_nonempty (u : K) (hu : u^3=2) :
    ∃ x : Fin 4 → K, actualSupportGuards u x (yWitness (K:=K)) := by
  obtain ⟨x,hg,_,hx0,hx1⟩ := independent_good_params_pinned (K:=K)
  obtain ⟨hm,hb⟩ := independent_support_guards_nonzero (K:=K)
  exact ⟨x,⟨hg,hx0,hx1,hm,hb,fun g q hq => independent_clearedQuarticGuard_nonzero u hu g q hq⟩⟩
theorem actual_independent_all_supports_disjoint (u i : K) (hu : u^3=2) (hi : i^2= -1) :
    ∃ x : Fin 4 → K, ∃ h : actualSupportGuards u x (yWitness (K:=K)),
      ∀ b : RRLabel, actualDivisorBlocksDisjoint u i x (yWitness (K:=K)) b hu hi h.good := by
  obtain ⟨x,h⟩ := actual_support_guards_nonempty u hu
  exact ⟨x,h,fun b => guarded_support_disjoint u i x _ b hu hi h⟩
noncomputable def guardedDegreeNineSubmodule (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (h : actualSupportGuards u x y) :
    Submodule K Γ(actualTwistedSheaf K (rrN b),⊤) :=
  degreeNineSectionSubmodule u i x y b hu hi h.good h.hx0 h.hx1 (guarded_support_disjoint u i x y b hu hi h)
theorem guarded_degree_nine_finrank_six (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (h : actualSupportGuards u x y)
    (hdet : (rrLeadingBlock b (rrChartMatrix u i x y b)).det≠0) :
    Module.finrank K (guardedDegreeNineSubmodule u i x y b hu hi h)=6 :=
  degreeNineSection_finrank_six u i x y b hu hi h.good h.hx0 h.hx1 _ hdet
#print axioms guarded_support_disjoint
#print axioms actual_independent_all_supports_disjoint
#print axioms guarded_degree_nine_finrank_six
end RR1296D3GuardedDegreeNine

