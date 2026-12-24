import RR1296D3AllLabelLocalSections
namespace RR1296D3AllLabelFixedWitnesses
open Polynomial RR1296D3QuarticJets RR1296D3InfinityActualBranch
open RR1296D3InfinityLeadingNonCancellation RR1296D3ActualRamifiedExistence RR1296D3BranchUnique
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
structure FixedWitnesses (u : K) where
  a : K
  a' : K
  hq : a^2+a+1=0
  hq' : a'^2+a'+1=0
  hne : a≠a'
  Z : PowerSeries K
  W : PowerSeries K
  S : PowerSeries K
  S' : PowerSeries K
  hz : PowerSeries.constantCoeff Z= -u/2
  hcZ : PowerSeries.C (4:K)*Z^3=localS (0:K)^6-1
  hw : PowerSeries.constantCoeff W=u/2
  hcW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6
  hs : PowerSeries.constantCoeff S=a
  hs' : PowerSeries.constantCoeff S'=a'
  hcS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3
  hcS' : S'^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3
theorem quadratic_pair_exists : ∃ a a' : K, a^2+a+1=0 ∧ a'^2+a'+1=0 ∧ a≠a' := by
  let D : Polynomial K := X^2+X+1
  have hcoeff : D.coeff 2=1 := by simp [D,coeff_add,coeff_X_pow,coeff_X,coeff_one]
  have hdeg : D.degree≠0 := by
    intro H
    have hd := coeff_eq_zero_of_degree_lt (show D.degree < (2:WithBot Nat) by rw [H]; decide)
    rw [hcoeff] at hd
    exact one_ne_zero hd
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root D hdeg
  change D.eval a=0 at ha
  have hq : a^2+a+1=0 := by simpa [D] using ha
  refine ⟨a,-1-a,hq,?_,?_⟩
  · linear_combination hq
  · intro H
    have he : 2*a+1=0 := by linear_combination H
    have hh : (3:K)=0 := by linear_combination 4*hq-(2*a+1)*he
    norm_num at hh
theorem quadratic_sixth (a : K) (h : a^2+a+1=0) : a^6=1 := by
  have H : a^3=1 := by
    apply sub_eq_zero.mp
    calc a^3-1=(a-1)*(a^2+a+1) := by ring
         _=0 := by rw [h,mul_zero]
  rw [show (6:Nat)=3*2 by decide,pow_mul,H,one_pow]
theorem fixedWitnesses_nonempty (u : K) (hu : u^3=2) : Nonempty (FixedWitnesses u) := by
  obtain ⟨a,a',hq,hq',hne⟩ := quadratic_pair_exists (K:=K)
  obtain ⟨S,hs,hcS⟩ := actual_ramified_branch_exists a (quadratic_sixth a hq)
  obtain ⟨S',hs',hcS'⟩ := actual_ramified_branch_exists a' (quadratic_sixth a' hq')
  have hc0 : (-u/2)^3=(-1/4:K) := by rw [div_pow,neg_pow,hu]; norm_num
  have hc1 : (u/2)^3=(1/4:K) := by rw [div_pow,hu]; norm_num
  have hn : (-u/2:K)≠0 := by intro H; rw [H] at hc0; norm_num at hc0
  obtain ⟨Z,⟨hz,hcZ⟩,_⟩ := actual_curve_series_exists_unique (0:K) (-u/2)
    (by norm_num) (by norm_num) hn (by rw [hc0]; norm_num)
  have HW : u/2 ∈ (infinityResiduePoly (K:=K)).roots := by
    apply (Polynomial.mem_roots (infinityResidue_monic (K:=K)).ne_zero).mpr
    change ((X^3-C (1/4:K) : Polynomial K).eval (u/2))=0
    simp [hc1]
  obtain ⟨W,⟨hw,hcW⟩,_⟩ := infinity_branch (u/2) HW
  exact ⟨⟨a,a',hq,hq',hne,Z,W,S,S',hz,hcZ,hw,hcW,hs,hs',hcS,hcS'⟩⟩
noncomputable def fixedData (u : K) (hu : u^3=2) : FixedWitnesses u :=
  Classical.choice (fixedWitnesses_nonempty u hu)
#print axioms fixedWitnesses_nonempty
end RR1296D3AllLabelFixedWitnesses

