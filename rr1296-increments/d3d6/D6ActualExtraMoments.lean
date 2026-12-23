import D6ActualExtraSpectral
set_option linter.all false
namespace D6ActualJbase
open Polynomial
variable {S I : Type*} [CommRing S] [Fintype I] [DecidableEq I]
noncomputable def linearRev (rho : S) : S[X] := 1 - C rho * X
theorem linearRev_coeff_head (u q : S[X]) (rho : S) (h : linearRev rho*q=u) :
    q.coeff 0=u.coeff 0 := by
  rw [←h,linearRev,sub_mul,one_mul,coeff_sub,mul_assoc,coeff_C_mul,coeff_X_mul_zero,mul_zero,sub_zero]
theorem linearRev_coeff_next (u q : S[X]) (rho : S) (h : linearRev rho*q=u) (n : Nat) :
    q.coeff (n+1)=u.coeff (n+1)+rho*q.coeff n := by
  rw [←h,linearRev,sub_mul,one_mul,coeff_sub,mul_assoc,coeff_C_mul,coeff_X_mul]
  ring
theorem linearRev_coeff (u q : S[X]) (rho : S) (h : linearRev rho*q=u) (n : Nat) :
    q.coeff n=∑ i : Fin (n+1), rho^i.val*u.coeff (n-i.val) := by
  induction n with
  | zero => simpa using linearRev_coeff_head u q rho h
  | succ n ih =>
    rw [linearRev_coeff_next u q rho h,ih,Finset.mul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,pow_zero,one_mul,Fin.val_succ,Nat.add_sub_add_right,pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
theorem spectral_moments_coeff (rho w : I → S) (n : Nat) :
    let f := fun j => linearRev (rho j)
    (spectralWeighted f (fun i => C (w i))).coeff n =
      ∑ t : Fin (n+1), (∑ i, w i * rho i^t.val) * (allFactors f).coeff (n-t.val) := by
  dsimp only
  have hx (i : I) : linearRev (rho i) * omitOne (fun j => linearRev (rho j)) i =
      allFactors (fun j => linearRev (rho j)) := by
    unfold omitOne allFactors
    exact Finset.mul_prod_erase Finset.univ (fun j : I => linearRev (rho j)) (Finset.mem_univ i)
  simp only [spectralWeighted,finsetSum_coeff,coeff_C_mul,linearRev_coeff _ _ _ (hx _),Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
#print axioms spectral_moments_coeff
end D6ActualJbase


