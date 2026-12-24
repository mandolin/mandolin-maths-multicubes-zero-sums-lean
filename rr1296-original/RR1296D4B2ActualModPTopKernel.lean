import RR1296D4B2AdjugateTopCriterion
namespace RR1296D4B2ActualModPTopKernel
open Polynomial
variable {K : Type*} [Field K]
noncomputable def actualRepresentative (f : K[X]) (hf : f.Monic) (x : AdjoinRoot f) : K[X] := AdjoinRoot.modByMonicHom hf x
theorem actual_rep_degree_lt (f : K[X]) (hf : f.Monic) (hd : f.natDegree=33) (x : AdjoinRoot f) :
    (actualRepresentative f hf x).natDegree<33 := by
  have hf1 : f≠1 := by intro h; rw [h,natDegree_one] at hd; omega
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective (g:=f) x
  rw [actualRepresentative,AdjoinRoot.modByMonicHom_mk,←hd]
  exact natDegree_modByMonic_lt p hf hf1
theorem actual_factor_at_root (f : K[X]) (hf : f.Monic) (hd : f.natDegree=33) (t : K) (ht : f.eval t=0) :
    ∃ f1 : K[X], f=(X-C t)*f1 ∧ f1.Monic ∧ f1.natDegree=32 := by
  let f1 := f /ₘ (X-C t)
  have he := modByMonic_add_div f (X-C t)
  rw [modByMonic_X_sub_C_eq_C_eval,ht,map_zero,zero_add] at he
  have h0 : f1≠0 := by intro e; rw [show f /ₘ (X-C t)=f1 by rfl,e,mul_zero] at he; exact hf.ne_zero he.symm
  change (X-C t)*f1=f at he
  have hdeg : f1.natDegree=32 := by
    have E := congrArg natDegree he
    rw [natDegree_mul (X_sub_C_ne_zero t) h0,natDegree_X_sub_C,hd] at E
    omega
  have hm : f1.Monic := by
    unfold Monic
    have E := congrArg leadingCoeff he
    rw [leadingCoeff_mul,leadingCoeff_X_sub_C,one_mul,hf.leadingCoeff] at E
    exact E
  exact ⟨f1,he.symm,hm,hdeg⟩
theorem actual_kernel_top_coeff (f f1 : K[X]) (hf : f.Monic) (hd : f.natDegree=33) (hd1 : f1.natDegree=32)
    (t : K) (hfactor : f=(X-C t)*f1) (alpha x : AdjoinRoot f)
    (hdiv : alpha∣AdjoinRoot.root f-AdjoinRoot.of f t)
    (hkill : alpha*x=0) (htop : (actualRepresentative f hf x).coeff 32=0) : x=0 := by
  let r := actualRepresentative f hf x
  have hr : AdjoinRoot.mk f r=x := AdjoinRoot.mk_leftInverse hf x
  have hrd := actual_rep_degree_lt f hf hd x
  change r.natDegree<33 at hrd
  by_contra hx
  have hr0 : r≠0 := by intro e; rw [e,map_zero] at hr; exact hx hr.symm
  obtain ⟨b,hb⟩ := hdiv
  have H : (AdjoinRoot.root f-AdjoinRoot.of f t)*x=0 := by rw [hb,show alpha*b*x=alpha*x*b by ring,hkill,zero_mul]
  have H0 : AdjoinRoot.mk f ((X-C t)*r)=0 := by rw [map_mul,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C,hr,H]
  obtain ⟨q,hq⟩ := (AdjoinRoot.mk_eq_zero.mp H0)
  have he : r=f1*q := mul_left_cancel₀ (X_sub_C_ne_zero t) (by simpa only [hfactor,mul_assoc] using hq)
  have hq0 : q≠0 := by intro e; rw [e,mul_zero] at he; exact hr0 he
  have hf10 : f1≠0 := by intro e; rw [e,zero_mul] at he; exact hr0 he
  have hd32 : r.natDegree=32 := by
    have E := congrArg natDegree he
    rw [natDegree_mul hf10 hq0,hd1] at E
    omega
  have hC : r.coeff r.natDegree≠0 := leadingCoeff_ne_zero.mpr hr0
  rw [hd32] at hC
  exact hC htop
#print axioms actual_factor_at_root
#print axioms actual_kernel_top_coeff
end RR1296D4B2ActualModPTopKernel


