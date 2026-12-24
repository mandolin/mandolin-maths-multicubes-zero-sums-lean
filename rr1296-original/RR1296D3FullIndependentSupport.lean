import RR1296D3QuarticSupportWitness
namespace RR1296D3FullIndependentSupport
open Multicubes Polynomial RR1296D3Bridge RR1296D3ActiveCurvePoints
open RR1296D3ActiveSimpleRoots RR1296D3ActiveSupportConditions RR1296D3FixedSupportAvoidance
open RR1296D3QuarticSupportWitness
variable {K : Type*} [Field K] [CharZero K]
def yWitness : Fin 4 → K := ![2,3,4,5]
theorem independent_good_params_pinned [IsAlgClosed K] :
    ∃ x : Fin 4 → K, goodParams x (yWitness (K:=K)) ∧ supportConditions (yWitness (K:=K)) ∧ x 0≠0 ∧ x 1≠0 := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (3/4:K) (by decide : 0<3)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (2:K) (by decide : 0<3)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (15/4:K) (by decide : 0<3)
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (21:K) (by decide : 0<3)
  let x : Fin 4 → K := ![a,b,c,d]
  have ha0 : a≠0 := by intro h; rw [h] at ha; norm_num at ha
  have hb0 : b≠0 := by intro h; rw [h] at hb; norm_num at hb
  have hc0 : c≠0 := by intro h; rw [h] at hc; norm_num at hc
  refine ⟨x,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [x,yWitness,ha,hb,hc] <;> norm_num
  · change (5:K)^2=d^3+4
    norm_num [hd]
  · norm_num [yWitness]
  · norm_num [yWitness]
  · simpa [x] using hc0
  · change (5:K)+2≠0
    norm_num
  · change (5:K)-2≠0
    norm_num
  · change (2:K)*3≠1 ∧ (2:K)^2-2*4*2+1≠0 ∧ (2:K)^2+(2-5)/(2+5)≠0 ∧ 1-2*4*(3:K)+3^2≠0 ∧ 1+(2-5)/(2+5)*(3:K)^2≠0 ∧ ((2-5)/(2+5)-1:K)^2+4*((2-5)/(2+5):K)*4^2≠0
    norm_num
  · simpa [x] using ha0
  · simpa [x] using hb0
theorem all_independent_active_support_conditions [IsAlgClosed K] (u : K) (hu : u^3=2) :
    ∃ x : Fin 4 → K,
      goodParams x (yWitness (K:=K)) ∧
      (∀ g : Fin 4, (rrVariableDivisor (yWitness (K:=K)) g).Splits ∧
        (rrVariableDivisor (yWitness (K:=K)) g).roots.Nodup) ∧
      (∀ g : Fin 4, ∀ a ∈ (rrVariableDivisor (yWitness (K:=K)) g).roots,
        a≠0 ∧ a^6≠1 ∧ a^6≠ -1 ∧ (rrVariableZ x (yWitness (K:=K)) g).eval a≠0 ∧
        4*((rrVariableZ x (yWitness (K:=K)) g).eval a)^3=a^6-1 ∧
        (∀ k : Fin 4, g≠k → (rrVariableDivisor (yWitness (K:=K)) k).eval a≠0) ∧
        (∀ q : Nat, q=6 ∨ q=7 → (quarticD u q).eval a≠0)) := by
  obtain ⟨x,hg,hs,hx0,hx1⟩ := independent_good_params_pinned (K:=K)
  have hb : branchAvoid (yWitness (K:=K)) := by
    change (2:K)^2+1≠0 ∧ (3:K)^2+1≠0 ∧ (4:K)≠0 ∧ (5:K)≠0
    norm_num
  refine ⟨x,hg,?_,?_⟩
  · intro g
    exact ⟨IsAlgClosed.splits _,active_roots_nodup x (yWitness (K:=K)) g hg⟩
  · intro g a ha
    have hroot := Polynomial.isRoot_of_mem_roots ha
    refine ⟨active_root_nonzero x (yWitness (K:=K)) g a hg hroot,
       active_avoids_fixed_branchpoints x (yWitness (K:=K)) hg hx0 hx1 g a hroot,
       active_avoids_fixed_sixth_neg_one x (yWitness (K:=K)) hg hb g a hroot,
       actual_active_Z_nonzero x (yWitness (K:=K)) hg hx0 hx1 g a hroot,
       active_root_formula x (yWitness (K:=K)) g a hg hroot,?_,?_⟩
    · intro k hneq
      exact distinct_active_roots x (yWitness (K:=K)) hg hs g k hneq a hroot
    · intro q hq
      exact independent_active_avoids_actual_quartics u a hu g q hq hroot
#print axioms independent_good_params_pinned
#print axioms all_independent_active_support_conditions
end RR1296D3FullIndependentSupport