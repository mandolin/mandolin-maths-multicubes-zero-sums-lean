import RR1296D4B2PrincipalIndexNoDedekind
import Mathlib.Tactic.ComputeDegree
namespace RR1296D4B2ActualNormSign
open Polynomial RR1296D4B2ActualTargetInterpolation RR1296D4B2ActualIdealIndex RR1296D4B2ActualPrimeIdealProduct RR1296D4B2PrincipalIndexNoDedekind
open scoped BigOperators
theorem targetP_degree_six : (targetP:ℤ[X]).natDegree=6 := by unfold targetP; compute_degree!
theorem actual_source_f_monic_degree33 (g : ℤ[X]) (hm : g.Monic) (hd : g.natDegree=11) :
    (g^3-targetP).Monic∧(g^3-targetP).natDegree=33 := by
  have hP0 : (targetP:ℤ[X])≠0 := by intro e; have H := targetP_degree_six; rw [e,natDegree_zero] at H; omega
  have hLT : (targetP:ℤ[X]).natDegree<(g^3).natDegree := by rw [targetP_degree_six,natDegree_pow,hd]; decide
  exact ⟨(hm.pow 3).sub_of_left ((natDegree_lt_natDegree_iff hP0).mp hLT),by rw [natDegree_sub_eq_left_of_natDegree_lt hLT,natDegree_pow,hd]⟩
theorem degree33_norm_neg (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33) (a : AdjoinRoot f) :
    Algebra.norm ℤ (-a)=-(Algebra.norm ℤ a) := by
  letI := hf.free_adjoinRoot
  letI := hf.finite_adjoinRoot
  have hdim : Module.finrank ℤ (AdjoinRoot f)=33 := (AdjoinRoot.powerBasis' hf).finrank.trans hd
  rw [←neg_one_mul,map_mul]
  have hneg : Algebra.norm ℤ (-1:AdjoinRoot f)=-1 := by
    calc Algebra.norm ℤ (-1:AdjoinRoot f)=Algebra.norm ℤ (algebraMap ℤ (AdjoinRoot f) (-1:ℤ)) := by simp
      _=(-1:ℤ)^33 := by rw [Algebra.norm_algebraMap,hdim]
      _=(-1:ℤ) := by norm_num
  rw [hneg,neg_one_mul]
theorem actual_degree33_norm_pos_generator (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33) (a : AdjoinRoot f)
    (N : ℕ) (h : (Algebra.norm ℤ a).natAbs=N) : ∃ b : AdjoinRoot f,
      Ideal.span ({b}:Set (AdjoinRoot f))=Ideal.span ({a}:Set (AdjoinRoot f)) ∧ Algebra.norm ℤ b=(N:ℤ) := by
  by_cases h0 : 0≤Algebra.norm ℤ a
  · use a
    refine ⟨rfl,?_⟩
    have E := congrArg (fun m : ℕ => (m:ℤ)) h
    rw [Int.natAbs_of_nonneg h0] at E
    exact E
  · use -a
    refine ⟨Ideal.span_singleton_neg a,?_⟩
    rw [degree33_norm_neg f hf hd a]
    have E : ((-(Algebra.norm ℤ a)).natAbs:ℤ)=(N:ℤ) := by rw [Int.natAbs_neg,h]
    rw [Int.natAbs_of_nonneg (by omega)] at E
    exact E
theorem actual_degree33_principal_nine_norm_exact (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33)
    (n q : ℕ) [Fact q.Prime] (hn : 0<n) (t : ℤ) (s : Fin 9→ℤ)
    (hc : IsCoprime (n:ℤ) (q:ℤ)) (hs : Function.Injective (fun i=>(s i:ZMod q)))
    (ht : (n:ℤ)∣f.eval t) (hq : ∀ i, (q:ℤ)∣f.eval (s i))
    (a : AdjoinRoot f) (ha : Function.Injective (fun b : AdjoinRoot f=>a*b))
    (hprincipal : sourceIdeal f n t*∏ i : Fin 9,sourceIdeal f q (s i)=Ideal.span ({a}:Set (AdjoinRoot f))) :
    ∃ b : AdjoinRoot f, sourceIdeal f n t*∏ i : Fin 9,sourceIdeal f q (s i)=Ideal.span ({b}:Set (AdjoinRoot f)) ∧
      Algebra.norm ℤ b=((n*q^9:ℕ):ℤ) := by
  letI := hf.free_adjoinRoot
  letI := hf.finite_adjoinRoot
  have H := principal_nine_q_index_norm f n q hn t s hc hs ht hq a ha hprincipal
  obtain ⟨b,hb,hN⟩ := actual_degree33_norm_pos_generator f hf hd a (n*q^9) H
  exact ⟨b,hprincipal.trans hb.symm,hN⟩
#print axioms actual_source_f_monic_degree33
#print axioms actual_degree33_principal_nine_norm_exact
end RR1296D4B2ActualNormSign

