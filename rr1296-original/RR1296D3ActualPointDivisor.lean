import RR1296D3ActualSupportMass
import RR1296D3ActualPointStalk
import Mathlib.Data.Finsupp.Weight
namespace RR1296D3ActualPointDivisor
open AlgebraicGeometry Polynomial Multicubes
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk
open RR1296D3ActualWeierstrassGeometry RR1296D3ActualWeierstrassRoots RR1296D3ActualSupportMass RR1296D3ActiveCurvePoints
open RR1296D3Quartic RR1296D3AllLabelFixedWitnesses RR1296D3Bridge
open scoped BigOperators
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def pointDegree : (↥(actualCurve K) →₀ ℤ) →+ ℤ := Finsupp.weight (fun _ => 1)
noncomputable def pointDiv (p : actualCurve K) (n : ℤ) : ↥(actualCurve K) →₀ ℤ := by classical exact Finsupp.single p n
theorem pointDegree_pointDiv (p : actualCurve K) (n : ℤ) : pointDegree (pointDiv p n)=n := by
  classical
  simp [pointDegree,pointDiv,Finsupp.weight_single]
noncomputable def pointSum {α : Type*} (s : Finset α) (f : ∀ a∈s, actualCurve K) (n : ℤ) : ↥(actualCurve K) →₀ ℤ := by
  classical exact ∑ a : s, pointDiv (f a.val a.property) n
theorem pointDegree_pointSum {α : Type*} (s : Finset α) (f : ∀ a∈s, actualCurve K) (n : ℤ) :
    pointDegree (pointSum s f n) = (s.card : ℤ)*n := by
  classical
  simp [pointSum,map_sum,pointDegree_pointDiv,Fintype.card_coe]
theorem cube_root_mem [DecidableEq K] {c a : K} (h : a ∈ (X^3-C c : Polynomial K).roots.toFinset) : a^3=c := by
  have H := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp h)
  change (X^3-C c : Polynomial K).eval a=0 at H
  exact sub_eq_zero.mp (by simpa using H)
noncomputable def infinityPointDivisor : ↥(actualCurve K) →₀ ℤ := by
  classical
  exact pointSum (X^3-C (1/4:K) : Polynomial K).roots.toFinset
    (fun c hc => iChart K (infinityPoint c (by rw [cube_root_mem hc]; norm_num))) 1
noncomputable def activePointDivisor (x y : Fin 4 → K) (hg : goodParams x y) (g : Fin 4) : ↥(actualCurve K) →₀ ℤ := by
  classical
  exact pointSum (rrVariableDivisor y g).roots.toFinset (fun a ha =>
    fChart K (finitePoint a ((rrVariableZ x y g).eval a) (active_root_formula x y g a hg (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha))))) 1
noncomputable def quarticPointDivisor (u : K) (hu : u^3=2) (g : ℕ) (n : ℤ) : ↥(actualCurve K) →₀ ℤ := by
  classical
  exact pointSum (quarticD u g).roots.toFinset (fun a ha => fChart K (finitePoint a ((quarticZ u g).eval a)
    (RR1296D3Constants.actual_quartic_constants u a g hu (Multiset.mem_toFinset.mp ha)).1)) n
noncomputable def weierPointDivisor (u i : K) (hu : u^3=2) (hi : i^2= -1) (g : ℕ) (n : ℤ) : ↥(actualCurve K) →₀ ℤ := by
  classical
  exact ∑ w : (weierD u i g).roots.toFinset, pointSum (X^3-C (2*w.val^3) : Polynomial K).roots.toFinset
    (fun s hs => fChart K (finitePoint s (s*w.val) (actual_weier_point u i w.val s g hu hi
      (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp w.property)) (cube_root_mem hs)).1)) n
theorem infinityPointDivisor_degree : pointDegree (infinityPointDivisor (K:=K))=3 := by
  classical
  unfold infinityPointDivisor
  rw [pointDegree_pointSum]
  change (distinctRootCount (X^3-C (1/4:K)) : ℤ)*1=3
  rw [infinitySupportCount_eq]; norm_num
theorem activePointDivisor_degree (x y : Fin 4 → K) (hg : goodParams x y) (g : Fin 4) :
    pointDegree (activePointDivisor x y hg g)=(rrVariableRows g : ℤ) := by
  classical
  unfold activePointDivisor
  rw [pointDegree_pointSum]
  change (distinctRootCount (rrVariableDivisor y g) : ℤ)*1=_
  rw [activeSupportCount_eq x y g hg,mul_one]
theorem quarticPointDivisor_degree (u : K) (hu : u^3=2) (g : ℕ) (n : ℤ) :
    pointDegree (quarticPointDivisor u hu g n)=4*n := by
  classical
  unfold quarticPointDivisor
  rw [pointDegree_pointSum]
  change (distinctRootCount (quarticD u g) : ℤ)*n=_
  rw [quarticSupportCount_eq u g hu]; rfl
theorem weierPointDivisor_degree (u i : K) (hu : u^3=2) (hi : i^2= -1) (g : ℕ) (n : ℤ) :
    pointDegree (weierPointDivisor u i hu hi g n)=6*n := by
  classical
  unfold weierPointDivisor
  rw [map_sum]
  simp_rw [pointDegree_pointSum]
  have H : ∀ w : (weierD u i g).roots.toFinset, (X^3-C (2*w.val^3) : Polynomial K).roots.toFinset.card=3 := by
    intro w
    have hW := weier_root_sixth u i w.val g hu hi (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp w.property))
    have hw0 : w.val≠0 := by intro h; rw [h] at hW; norm_num at hW
    change distinctRootCount (X^3-C (2*w.val^3))=3
    rw [distinctRootCount_eq _ (cubic_roots_nodup (2*w.val^3) (mul_ne_zero (by norm_num) (pow_ne_zero _ hw0))),natDegree_X_pow_sub_C]
  simp_rw [H]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe]
  change distinctRootCount (weierD u i g) • ((3:ℤ)*n)=6*n
  rw [distinctRootCount_eq _ (weier_roots_nodup u i g hu hi),(weier_degree_monic u i g).2]
  simp; ring
#print axioms infinityPointDivisor_degree
#print axioms activePointDivisor_degree
#print axioms quarticPointDivisor_degree
#print axioms weierPointDivisor_degree
end RR1296D3ActualPointDivisor
