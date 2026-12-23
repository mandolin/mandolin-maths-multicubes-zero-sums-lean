import D6ActualSremTape
import D6ActualNewton81
set_option linter.all false
namespace D6ActualJbase
open Polynomial
variable {K : Type*} [CommRing K]
theorem coeff_mul_fin (p q : K[X]) (n : Nat) :
    (p*q).coeff n=∑ j : Fin (n+1), p.coeff j.val*q.coeff (n-j.val) := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact (Fin.sum_univ_eq_sum_range (fun k=>p.coeff k*q.coeff (n-k)) (n+1)).symm
theorem sremTape_reads_true_quot (a b c d u w : K[X])
    (h : a*b-c*d=u*w) (h0 : u.coeff 0=1) (n : Fin 80) :
    sremTape (fun i=>(a*b-c*d).coeff i) (fun i=>u.coeff i) n.val=w.coeff n.val := by
  apply sremTape_matches (fun i=>(a*b-c*d).coeff i) (fun i=>u.coeff i) (fun i=>w.coeff i) h0 80 ?_ n.val n.isLt
  intro i _
  change (a*b-c*d).coeff i = ∑ j : Fin (i+1), w.coeff j.val * u.coeff (i-j.val)
  rw [h,mul_comm u w,coeff_mul_fin]
theorem sremTape_reads_production_quot (a b c d u w : K[X])
    (h : a*b-c*d=u*w) (h0 : u.coeff 0=1) (n : Fin 80) :
    sremTape (fun i=>∑ j : Fin (i+1), (a.coeff j.val*b.coeff (i-j.val)-c.coeff j.val*d.coeff (i-j.val)))
      (fun i=>u.coeff i) n.val=w.coeff n.val := by
  have hp : (fun i=>∑ j : Fin (i+1), (a.coeff j.val*b.coeff (i-j.val)-c.coeff j.val*d.coeff (i-j.val))) =
      fun i=>(a*b-c*d).coeff i := by
    funext i
    change (∑ j : Fin (i+1), (a.coeff j.val*b.coeff (i-j.val)-c.coeff j.val*d.coeff (i-j.val))) = (a*b-c*d).coeff i
    rw [Polynomial.coeff_sub,coeff_mul_fin,coeff_mul_fin,Finset.sum_sub_distrib]
  rw [hp,sremTape_reads_true_quot _ _ _ _ _ _ h h0]
#print axioms sremTape_reads_production_quot
end D6ActualJbase


