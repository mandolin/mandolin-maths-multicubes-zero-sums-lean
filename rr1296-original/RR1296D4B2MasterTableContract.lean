import RR1296D4B2MasterRawVecProducts
namespace RR1296D4B2MasterTableContract
open Polynomial AdjoinRoot RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawSteps RR1296D4B2MasterRawVecProducts
variable {K:Type*}[Field K][CharZero K]{d N:Nat}
set_option maxHeartbeats 1200000
lemma table_mk_power (u i:K)(D:K[X])(s:AdjoinRoot D)(step:RV d→RV d)
 (hs:∀v,mk D (pv u i (step v))=s*mk D (pv u i v))
 (T:Fin (N+1)→RV d)(h0:T 0=vOne)(hstep:∀j:Fin N,T j.succ=step (T j.castSucc))(hd:0<d):
 ∀j:Fin (N+1),mk D (pv u i (T j))=s^j.val:=by
 intro j
 induction j using Fin.induction with
 | zero=>simp [h0,pv_one u i hd]
 | succ j ih=>
   rw [hstep,hs,ih]
   change s*s^j.val=s^(j.val+1)
   rw [pow_succ]
   ring
lemma remainder_from_mk (u i:K)(D:RV d)(v:RV d)(p:K[X])
 (h:mk (monicD u i D) (pv u i v)=mk (monicD u i D) p):
 p%ₘ (monicD u i D)=pv u i v:=by
 have H:(monicD u i D)∣p-pv u i v:=mk_eq_zero.mp (by rw [map_sub,h,sub_self])
 rw [modByMonic_eq_of_dvd_sub (monicD_monic u i D) H]
 apply (modByMonic_eq_self_iff (monicD_monic u i D)).mpr
 rw [monicD_degree]
 exact pv_degree u i v
lemma pv_coeff (u i:K)(v:RV d)(k:Fin d):(pv u i v).coeff k.val=emb u i (v k):=by
 unfold pv
 rw [finsetSum_coeff,Finset.sum_eq_single k]
 · simp [coeff_C_mul,coeff_X_pow]
 · intro j _ hj
   have H:k.val≠j.val:=by intro h;apply hj;exact Fin.ext h.symm
   simp [coeff_C_mul,coeff_X_pow,H]
 · simp
#print axioms table_mk_power
#print axioms remainder_from_mk
#print axioms pv_coeff
end RR1296D4B2MasterTableContract


