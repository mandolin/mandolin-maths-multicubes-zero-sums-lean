import D6ActualResidualMap
import D6ActualSremReadTrue
set_option linter.all false
namespace D6ActualJbase
open Polynomial
variable {K : Type*} [CommRing K]
theorem trunc_coeff (a : K[X]) (d : Nat) (h : a.natDegree≤d) :
    truncated d a.coeff = a.coeff := by
  funext n
  by_cases e : n≤d
  · simp [truncated,e]
  · simp [truncated,e,coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree<n)]
theorem bounded_true_quot_residual_zero (a b c d u w : K[X])
    (h : a*b-c*d=u*w) (h0 : u.coeff 0=1) (ha : a.natDegree≤80) (hb : b.natDegree≤80)
    (hc : c.natDegree≤80) (hd : d.natDegree≤80) (hu : u.natDegree≤81) (hw : w.natDegree≤79) (i : Nat) :
    prodResidual a.coeff b.coeff c.coeff d.coeff u.coeff i=0 := by
  have vv (p q : K[X]) : conv p.coeff q.coeff=(p*q).coeff := by
    funext n
    exact (coeff_mul_fin p q n).symm
  have hP : (fun n=>(a*b).coeff n-(c*d).coeff n)=(a*b-c*d).coeff := by
    funext n
    simp
  have hQ : truncated 79 (sremTape (a*b-c*d).coeff u.coeff)=w.coeff := by
    funext n
    by_cases e : n≤79
    · rw [truncated,if_pos e]
      exact sremTape_reads_true_quot a b c d u w h h0 ⟨n,by omega⟩
    · simp [truncated,e,coeff_eq_zero_of_natDegree_lt (by omega : w.natDegree<n)]
  unfold prodResidual
  dsimp only
  rw [trunc_coeff _ _ ha,trunc_coeff _ _ hb,trunc_coeff _ _ hc,trunc_coeff _ _ hd,vv,vv,hP,hQ,trunc_coeff _ _ hu,vv]
  rw [←coeff_sub,h,mul_comm u w,sub_self]
#print axioms bounded_true_quot_residual_zero
end D6ActualJbase



