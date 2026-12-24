import RR1296D4B2ActualNumberFieldGammaRoots
namespace RR1296D4B2ActualTargetFMonic
open Polynomial RR1296D4B2ActualTargetInterpolation
set_option maxHeartbeats 1000000
lemma targetP_degree_lt {K:Type*}[CommRing K]:(targetP:K[X]).degree< (↑(33:ℕ):WithBot ℕ):=by
 rw [degree_lt_iff_coeff_zero]
 intro k hk
 have h0:k≠0:=by omega
 have h1:k≠1:=by omega
 have h2:k≠2:=by omega
 have h3:k≠3:=by omega
 have h4:k≠4:=by omega
 have h5:k≠5:=by omega
 have h6:k≠6:=by omega
 simp [targetP,coeff_add,coeff_X,coeff_X_pow,←C_ofNat,coeff_C_mul,h0,h1,h2,h3,h4,h5,h6,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm h6]
lemma actual_g_cube_f_monic_degree (g:ℤ[X])(hg:g.Monic)(h11:g.natDegree=11):
 (g^3-targetP).Monic ∧ (g^3-targetP).natDegree=33:=by
 have Hm:(g^3).Monic:=hg.pow 3
 have Hn:(g^3).natDegree=33:=by rw [natDegree_pow,h11]
 have Hd:(g^3:ℤ[X]).degree=33:=by rw [degree_eq_natDegree Hm.ne_zero,Hn];rfl
 have Hlt:(-(targetP:ℤ[X])).degree<(g^3:ℤ[X]).degree:=by rw [degree_neg,Hd];exact targetP_degree_lt
 rw [sub_eq_add_neg]
 exact ⟨Hm.add_of_left Hlt,by rw [natDegree_add_eq_left_of_degree_lt Hlt,Hn]⟩
#print axioms actual_g_cube_f_monic_degree
end RR1296D4B2ActualTargetFMonic

