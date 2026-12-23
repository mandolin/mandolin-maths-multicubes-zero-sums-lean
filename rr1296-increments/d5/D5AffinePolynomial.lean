import D5NoLinearFactorProof
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
namespace D5AffinePolynomial
open scoped BigOperators
open MvPolynomial
variable {σ:Type*} [Fintype σ] {K:Type*} [Field K]

theorem mon_degree_le_one (d:σ→₀Nat) (h:d.degree≤1) :
    d=0 ∨ ∃i:σ,d=Finsupp.single i 1 := by
  classical
  by_cases h0:d=0
  · exact Or.inl h0
  obtain ⟨i,hi⟩:=Finsupp.support_nonempty_iff.mpr h0
  have hc:d.support.card≤d.degree := by
    rw [Finsupp.degree_apply]
    calc
      d.support.card = ∑ j∈d.support,(1:Nat) := by simp
      _ ≤ ∑ j∈d.support,d j := by
        apply Finset.sum_le_sum
        intro j hj
        have H:=Finsupp.mem_support_iff.mp hj
        omega
  have hs:d.support={i} := by
    ext j
    constructor
    · intro hj
      exact Finset.mem_singleton.mpr ((Finset.card_le_one_iff.mp (hc.trans h)) hj hi)
    · intro hj
      have hj' := Finset.mem_singleton.mp hj
      simpa [hj'] using hi
  have hdi:d i=1 := by
    have hp:=Finsupp.mem_support_iff.mp hi
    rw [Finsupp.degree_apply,hs,Finset.sum_singleton] at h
    omega
  refine Or.inr ⟨i,?_⟩
  ext j
  by_cases hj:j=i
  · subst j
    simpa using hdi
  · have H:j∉d.support := by rw [hs]; simp [hj]
    simp [Finsupp.notMem_support_iff.mp H,Finsupp.single_apply,hj,Ne.symm hj]

theorem degree_le_one_repr (p:MvPolynomial σ K) (hp:p.totalDegree≤1) :
    p=C (p.coeff 0)+∑i,C (p.coeff (Finsupp.single i 1))*X i := by
  classical
  ext d
  simp only [coeff_add,coeff_C,coeff_sum,coeff_C_mul,coeff_X]
  by_cases h0:d=0
  · subst d
    simp [Finsupp.single_eq_zero]
  · by_cases h1:∃i:σ,d=Finsupp.single i 1
    · obtain ⟨i,rfl⟩:=h1
      have hne:(0:σ→₀Nat)≠Finsupp.single i 1 := Ne.symm (by simpa using (Nat.one_ne_zero:1≠0))
      rw [if_neg hne,zero_add,Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        have hneq:Finsupp.single j (1:Nat)≠Finsupp.single i 1 :=
          fun H=>hji ((Finsupp.single_left_injective (one_ne_zero: (1:Nat)≠0)) H)
        rw [coeff_X', if_neg hneq, mul_zero]
      · simp
    · have H:p.coeff d=0 := by
        by_contra hn
        have hm:d∈p.support:=mem_support_iff.mpr hn
        rcases mon_degree_le_one d ((le_totalDegree hm).trans hp) with H0|H1
        · exact h0 H0
        · exact h1 H1
      rw [H,if_neg (Ne.symm h0),zero_add]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hn:Finsupp.single i (1:Nat)≠d := fun e=>h1 ⟨i,e.symm⟩
      rw [coeff_X', if_neg hn, mul_zero]

noncomputable def affineLinear (p:MvPolynomial σ K): (σ→K)→ₗ[K] K where
  toFun x := ∑ i,p.coeff (Finsupp.single i 1)*x i
  map_add' x y := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem eval_affine (p:MvPolynomial σ K)(hp:p.totalDegree≤1)(x:σ→K):
    eval x p=p.coeff 0+affineLinear p x := by
  have H:=congrArg (eval x) (degree_le_one_repr p hp)
  simpa [eval_sum,affineLinear] using H

theorem affineLinear_ne_zero [Infinite K] (p:MvPolynomial σ K)(hp:p.totalDegree=1):
    affineLinear p≠0 := by
  intro H
  have hz:∀x:σ→K,eval x p=p.coeff 0 := by
    intro x
    rw [eval_affine p hp.le,H,LinearMap.zero_apply,add_zero]
  have E:p=C (p.coeff 0) := by
    apply MvPolynomial.funext
    intro x
    simp [hz x]
  rw [E,totalDegree_C] at hp
  omega

theorem degree_zero_unit_of_ne_zero (p:MvPolynomial σ K)(h:p.totalDegree=0)(hn:p≠0):
    IsUnit p := by
  apply MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
  refine ⟨isUnit_iff_ne_zero.mpr ?_,h⟩
  intro H
  have E: p=C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h
  exact hn (by rw [E,H,C_0])

theorem cubic_irreducible_of_no_linear_factor (p:MvPolynomial σ K)
    (hp:p.totalDegree=3)
    (hno:∀a b:MvPolynomial σ K,a.totalDegree=1→p≠a*b) :
    Irreducible p where
  not_isUnit H := by
    have H0:=(MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp H).2
    omega
  isUnit_or_isUnit a b hab := by
    by_cases ha:IsUnit a
    · exact Or.inl ha
    by_cases hb:IsUnit b
    · exact Or.inr hb
    have hpn:p≠0 := by
      intro H
      rw [H,totalDegree_zero] at hp
      omega
    have ha0:a≠0:=fun H=>hpn (by rw [hab,H,zero_mul])
    have hb0:b≠0:=fun H=>hpn (by rw [hab,H,mul_zero])
    have ha1:0<a.totalDegree:=Nat.pos_of_ne_zero fun H=>ha (degree_zero_unit_of_ne_zero a H ha0)
    have hb1:0<b.totalDegree:=Nat.pos_of_ne_zero fun H=>hb (degree_zero_unit_of_ne_zero b H hb0)
    have Hsum:a.totalDegree+b.totalDegree=3:=by
      simpa [totalDegree_mul_of_isDomain,ha0,hb0,hp] using congrArg totalDegree hab.symm
    have H : a.totalDegree=1 ∨ b.totalDegree=1 := by omega
    rcases H with H|H
    · exact (hno a b H hab).elim
    · exact (hno b a H (by rw [hab,mul_comm])).elim

theorem degree3_not_divides_degree2 (p q:MvPolynomial σ K)
    (hp:p.totalDegree=3)(hq:q.totalDegree≤2)(hq0:q≠0): ¬p∣q := by
  rintro ⟨r,hr⟩
  have hp0:p≠0 := by intro H; rw [H,totalDegree_zero] at hp; omega
  have hr0:r≠0 := fun H=>hq0 (by rw [hr,H,mul_zero])
  rw [hr,totalDegree_mul_of_isDomain hp0 hr0,hp] at hq
  omega

#print axioms mon_degree_le_one
#print axioms degree_le_one_repr
#print axioms eval_affine
#print axioms affineLinear_ne_zero
#print axioms cubic_irreducible_of_no_linear_factor
#print axioms degree3_not_divides_degree2
end D5AffinePolynomial
