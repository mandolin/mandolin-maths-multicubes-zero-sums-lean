import RR1296D3ActualSupportExtract
import RR1296D3ActualInfinityDisjoint
namespace RR1296D3ActualActiveBlockDisjoint
open AlgebraicGeometry Polynomial Multicubes
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk RR1296D3ActualPointDivisor
open RR1296D3ActualSupportExtract RR1296D3ActualNumericalPointInjective RR1296D3ActualInfinityDisjoint
open RR1296D3ActiveCurvePoints RR1296D3ActiveSupportConditions RR1296D3FixedSupportAvoidance RR1296D3ActiveSimpleRoots RR1296D3Bridge
open RR1296D3ActualWeierstrassGeometry
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
def supportDisjoint (A B : ↥(actualCurve K) →₀ ℤ) : Prop := ∀ z, A z=0 ∨ B z=0
theorem active_active_disjoint (x y : Fin 4 → K) (hg : goodParams x y) (hs : supportConditions y) (g k : Fin 4) (hneq : g≠k) :
    supportDisjoint (activePointDivisor x y hg g) (activePointDivisor x y hg k) := by
  intro z
  by_cases H : activePointDivisor x y hg g z=0
  · exact Or.inl H
  · right
    by_contra J
    obtain ⟨a,c,hc,ha,_,e⟩ := active_support x y hg g z H
    obtain ⟨a',c',hc',ha',_,e'⟩ := active_support x y hg k z J
    have E := (actual_finite_coords (e.trans e'.symm)).1
    exact distinct_active_roots x y hg hs g k hneq a ha (E.symm ▸ ha')
theorem active_quartic_disjoint (x y : Fin 4 → K) (hg : goodParams x y) (u : K) (hu : u^3=2)
    (g : Fin 4) (q : ℕ) (n : ℤ) (hcop : IsCoprime (rrVariableDivisor y g) (quarticD u q)) :
    supportDisjoint (activePointDivisor x y hg g) (quarticPointDivisor u hu q n) := by
  intro z
  by_cases H : activePointDivisor x y hg g z=0
  · exact Or.inl H
  · right
    by_contra J
    obtain ⟨a,c,hc,ha,_,e⟩ := active_support x y hg g z H
    obtain ⟨a',c',hc',ha',_,e'⟩ := quartic_support u hu q n z J
    have E := (actual_finite_coords (e.trans e'.symm)).1
    exact active_avoids_fixed_quartic_conditional y g u a q ha hcop (E.symm ▸ Polynomial.isRoot_of_mem_roots ha')
theorem active_weier_disjoint (x y : Fin 4 → K) (hg : goodParams x y) (hb : branchAvoid y)
    (u i : K) (hu : u^3=2) (hi : i^2= -1) (g : Fin 4) (q : ℕ) (n : ℤ) :
    supportDisjoint (activePointDivisor x y hg g) (weierPointDivisor u i hu hi q n) := by
  intro z
  by_cases H : activePointDivisor x y hg g z=0
  · exact Or.inl H
  · right
    by_contra J
    obtain ⟨a,c,hc,ha,_,e⟩ := active_support x y hg g z H
    obtain ⟨w,a',hc',hw,ha',e'⟩ := weier_support u i hu hi q n z J
    have E := (actual_finite_coords (e.trans e'.symm)).1
    exact active_avoids_fixed_sixth_neg_one x y hg hb g a ha (E.symm ▸ weierstrass_fixed_projection a' (a'*w) w hc' rfl ha')
theorem active_finite_fixed_disjoint (x y : Fin 4 → K) (hg : goodParams x y)
    (hx0 : x 0≠0) (hx1 : x 1≠0) (g : Fin 4) (a c : K) (hc : 4*c^3=a^6-1)
    (hf : a=0 ∨ a^6=1) (n : ℤ) :
    supportDisjoint (activePointDivisor x y hg g) (pointDiv (fChart K (finitePoint a c hc)) n) := by
  classical
  intro z
  by_cases H : activePointDivisor x y hg g z=0
  · exact Or.inl H
  · right
    by_contra J
    obtain ⟨b,d,hd,ha,_,e⟩ := active_support x y hg g z H
    have E : fChart K (finitePoint a c hc)=z := by
      by_contra hh
      exact J (by simp [pointDiv,Finsupp.single_apply,hh])
    have Q := (actual_finite_coords (e.trans E.symm)).1
    subst a
    rcases hf with h0|h1
    · exact active_root_nonzero x y g b hg ha h0
    · exact active_avoids_fixed_branchpoints x y hg hx0 hx1 g b ha h1
theorem active_infinity_disjoint (x y : Fin 4 → K) (hg : goodParams x y)
    (g : Fin 4) (c : K) (hc : 4*c^3=1) (n : ℤ) :
    supportDisjoint (activePointDivisor x y hg g) (pointDiv (iChart K (infinityPoint c hc)) n) := by
  classical
  intro z
  by_cases H : activePointDivisor x y hg g z=0
  · exact Or.inl H
  · right
    by_contra J
    obtain ⟨b,d,hd,ha,_,e⟩ := active_support x y hg g z H
    have E : iChart K (infinityPoint c hc)=z := by
      by_contra hh
      exact J (by simp [pointDiv,Finsupp.single_apply,hh])
    exact actual_infinity_not_finite c hc ⟨finitePoint b d hd,e.trans E.symm⟩
#print axioms active_active_disjoint
#print axioms active_quartic_disjoint
#print axioms active_weier_disjoint
#print axioms active_finite_fixed_disjoint
#print axioms active_infinity_disjoint
end RR1296D3ActualActiveBlockDisjoint
