import RR1296D3ActualActiveBlockDisjoint
namespace RR1296D3ActualFixedBlockDisjoint
open AlgebraicGeometry Polynomial Multicubes
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk RR1296D3ActualPointDivisor
open RR1296D3ActualSupportExtract RR1296D3ActualNumericalPointInjective RR1296D3ActualInfinityDisjoint
open RR1296D3ActiveCurvePoints RR1296D3FixedSupportAvoidance RR1296D3Bridge RR1296D3ActualActiveBlockDisjoint
open RR1296D3ActualWeierstrassGeometry RR1296D3FixedQuarticDisjoint RR1296D3FixedWeierDisjoint
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
theorem supportDisjoint_symm {A B : ↥(actualCurve K) →₀ ℤ} (h : supportDisjoint A B) : supportDisjoint B A :=
  fun z => (h z).symm
theorem quartic_weier_disjoint (u i : K) (hu : u^3=2) (hi : i^2= -1)
    (q g : ℕ) (hq : q=6 ∨ q=7) (n m : ℤ) :
    supportDisjoint (quarticPointDivisor u hu q n) (weierPointDivisor u i hu hi g m) := by
  intro z
  by_cases H : quarticPointDivisor u hu q n z=0
  · exact Or.inl H
  · right
    by_contra J
    obtain ⟨a,c,hc,ha,_,e⟩ := quartic_support u hu q n z H
    obtain ⟨w,a',hc',hw,ha',e'⟩ := weier_support u i hu hi g m z J
    have E := (actual_finite_coords (e.trans e'.symm)).1
    have hneg := weierstrass_fixed_projection a' (a'*w) w hc' rfl ha'
    rw [← E] at hneg
    rcases hq with rfl|rfl
    · exact quartic_positive_avoids_neg_sixth u a hu (Polynomial.isRoot_of_mem_roots ha) hneg
    · exact quartic_negative_avoids_neg_sixth u a hu (Polynomial.isRoot_of_mem_roots ha) hneg
theorem quartic_quartic_disjoint (u : K) (hu : u^3=2) (n m : ℤ) :
    supportDisjoint (quarticPointDivisor u hu 6 n) (quarticPointDivisor u hu 7 m) := by
  intro z
  by_cases H : quarticPointDivisor u hu 6 n z=0
  · exact Or.inl H
  · right
    by_contra J
    obtain ⟨a,c,hc,ha,_,e⟩ := quartic_support u hu 6 n z H
    obtain ⟨a',c',hc',ha',_,e'⟩ := quartic_support u hu 7 m z J
    have E := (actual_finite_coords (e.trans e'.symm)).1
    exact quartic_opposite_disjoint u a hu (Polynomial.isRoot_of_mem_roots ha) (E.symm ▸ Polynomial.isRoot_of_mem_roots ha')
theorem weier_weier_disjoint (u i : K) (hu : u^3=2) (hi : i^2= -1) (n m : ℤ) :
    supportDisjoint (weierPointDivisor u i hu hi 2 n) (weierPointDivisor u i hu hi 3 m) := by
  intro z
  by_cases H : weierPointDivisor u i hu hi 2 n z=0
  · exact Or.inl H
  · right
    by_contra J
    obtain ⟨w,a,hc,hw,ha,e⟩ := weier_support u i hu hi 2 n z H
    obtain ⟨w',a',hc',hw',ha',e'⟩ := weier_support u i hu hi 3 m z J
    have E := actual_finite_coords (e.trans e'.symm)
    have hneg := weierstrass_fixed_projection a (a*w) w hc rfl ha
    have h0 : a≠0 := by intro h; rw [h] at hneg; norm_num at hneg
    have ee := E.2
    rw [← E.1] at ee
    have ew : w=w' := mul_left_cancel₀ h0 ee
    exact fixed_weier_opposite_disjoint u i w hu hi hw (ew.symm ▸ hw')
theorem fixed_point_nonzero (p z : actualCurve K) (n : ℤ) (H : pointDiv p n z≠0) : p=z := by
  classical
  by_contra h
  exact H (by simp [pointDiv,h])
theorem quartic_finite_fixed_disjoint (u : K) (hu : u^3=2) (q : ℕ) (n m : ℤ)
    (a c : K) (hc : 4*c^3=a^6-1) (hf : a=0 ∨ a^6=1) :
    supportDisjoint (quarticPointDivisor u hu q n) (pointDiv (fChart K (finitePoint a c hc)) m) := by
  intro z
  by_cases H : quarticPointDivisor u hu q n z=0
  · exact Or.inl H
  · right
    by_contra J
    obtain ⟨b,d,hd,hb,_,e⟩ := quartic_support u hu q n z H
    have E := (actual_finite_coords (e.trans (fixed_point_nonzero _ _ _ J).symm)).1
    subst a
    rcases hf with h0|h1
    · subst b
      exact quartic_avoids_zero u hu q (Polynomial.isRoot_of_mem_roots hb)
    · exact quartic_avoids_branchpoints u b hu q hb h1
theorem weier_finite_fixed_disjoint (u i : K) (hu : u^3=2) (hi : i^2= -1) (q : ℕ) (n m : ℤ)
    (a c : K) (hc : 4*c^3=a^6-1) (hf : a=0 ∨ a^6=1) :
    supportDisjoint (weierPointDivisor u i hu hi q n) (pointDiv (fChart K (finitePoint a c hc)) m) := by
  intro z
  by_cases H : weierPointDivisor u i hu hi q n z=0
  · exact Or.inl H
  · right
    by_contra J
    obtain ⟨w,b,hd,hw,hb,e⟩ := weier_support u i hu hi q n z H
    have E := (actual_finite_coords (e.trans (fixed_point_nonzero _ _ _ J).symm)).1
    subst a
    have hneg := weierstrass_fixed_projection b (b*w) w hd rfl hb
    rcases hf with h0|h1
    · rw [h0] at hneg
      norm_num at hneg
    · rw [h1] at hneg
      norm_num at hneg
theorem quartic_infinity_disjoint (u : K) (hu : u^3=2) (q : ℕ) (n m : ℤ)
    (c : K) (hc : 4*c^3=1) :
    supportDisjoint (quarticPointDivisor u hu q n) (pointDiv (iChart K (infinityPoint c hc)) m) := by
  intro z
  by_cases H : quarticPointDivisor u hu q n z=0
  · exact Or.inl H
  · right
    by_contra J
    obtain ⟨b,d,hd,hb,_,e⟩ := quartic_support u hu q n z H
    exact actual_infinity_not_finite c hc ⟨finitePoint b d hd,e.trans (fixed_point_nonzero _ _ _ J).symm⟩
theorem weier_infinity_disjoint (u i : K) (hu : u^3=2) (hi : i^2= -1) (q : ℕ) (n m : ℤ)
    (c : K) (hc : 4*c^3=1) :
    supportDisjoint (weierPointDivisor u i hu hi q n) (pointDiv (iChart K (infinityPoint c hc)) m) := by
  intro z
  by_cases H : weierPointDivisor u i hu hi q n z=0
  · exact Or.inl H
  · right
    by_contra J
    obtain ⟨w,b,hd,hw,hb,e⟩ := weier_support u i hu hi q n z H
    exact actual_infinity_not_finite c hc ⟨finitePoint b (b*w) hd,e.trans (fixed_point_nonzero _ _ _ J).symm⟩
theorem singleton_disjoint (p q : actualCurve K) (n m : ℤ) (h : p≠q) :
    supportDisjoint (pointDiv p n) (pointDiv q m) := by
  intro z
  by_cases H : pointDiv p n z=0
  · exact Or.inl H
  · right
    by_contra J
    exact h ((fixed_point_nonzero _ _ _ H).trans (fixed_point_nonzero _ _ _ J).symm)
#print axioms quartic_weier_disjoint
#print axioms quartic_quartic_disjoint
#print axioms weier_weier_disjoint
#print axioms quartic_finite_fixed_disjoint
#print axioms weier_finite_fixed_disjoint
#print axioms quartic_infinity_disjoint
#print axioms weier_infinity_disjoint
#print axioms singleton_disjoint
end RR1296D3ActualFixedBlockDisjoint

