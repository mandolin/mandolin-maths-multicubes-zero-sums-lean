import RR1296D4B2MasterRawSteps
namespace RR1296D4B2MasterRawVecProducts
open Polynomial AdjoinRoot RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawSteps
variable {K:Type*}[Field K][CharZero K]{d:Nat}
set_option maxHeartbeats 1000000
def vscale (a:Raw)(v:RV d):RV d:=fun j=>rawQMul a (v j)
def iter (step:RV d→RV d)(v:RV d):Nat→RV d
 | 0=>v
 | n+1=>step (iter step v n)
def vMul (step:RV d→RV d)(p q:RV d):RV d:=
 ∑ k:Fin d,vscale (q k) (iter step p k.val)
def vOne : RV d:=fun j=>if j.val=0 then ratRaw 1 else 0
def vPow (step:RV d→RV d)(p:RV d):Nat→RV d
 | 0 =>vOne
 | n+1 =>vMul step (vPow step p n) p
lemma pv_zero (u i:K):pv u i (0:RV d)=0:=by simp [pv,emb_zero]
lemma pv_add (u i:K)(a b:RV d):pv u i (a+b)=pv u i a+pv u i b:=by
 simp [pv,Pi.add_apply,emb_add,map_add,add_mul,Finset.sum_add_distrib]
lemma pv_scale (u i:K)(hu:u^3=2)(hi:i^2= -1)(a:Raw)(v:RV d):
 pv u i (vscale a v)=C (emb u i a)*pv u i v:=by
 simp [pv,vscale,emb_mul u i hu hi,map_mul,Finset.mul_sum,mul_assoc]
lemma pv_sum {α:Type*}(u i:K)(s:Finset α)(f:α→RV d):
 pv u i (∑k∈s,f k)=∑k∈s,pv u i (f k):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [pv_zero]
 | insert a s ha ih=>simp [Finset.sum_insert ha,pv_add,ih]
lemma iter_mk (u i:K)(D:K[X])(step:RV d→RV d)
 (hs:∀v,mk D (pv u i (step v))=mk D X*mk D (pv u i v))(v:RV d)(n:Nat):
 mk D (pv u i (iter step v n))=(mk D X)^n*mk D (pv u i v):=by
 induction n with
 | zero=>simp [iter]
 | succ n ih=>
   rw [iter,hs,ih,pow_succ];ring
lemma vmul_mk (u i:K)(hu:u^3=2)(hi:i^2= -1)(D:K[X])(step:RV d→RV d)
 (hs:∀v,mk D (pv u i (step v))=mk D X*mk D (pv u i v))(p q:RV d):
 mk D (pv u i (vMul step p q))=mk D (pv u i p)*mk D (pv u i q):=by
 unfold vMul
 rw [pv_sum,map_sum]
 simp_rw [pv_scale u i hu hi,map_mul,iter_mk u i D step hs]
 unfold pv
 simp only [map_sum]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw [map_mul,map_pow]
 ring
lemma pv_one (u i:K)(hd:0<d):pv u i (vOne:RV d)=1:=by
 unfold pv vOne
 rw [Finset.sum_eq_single (⟨0,hd⟩:Fin d)]
 · simp [emb_rat]
 · intro b _ hb
   have H:b.val≠0:=by intro h;apply hb;apply Fin.ext;exact h
   simp [H,emb_zero]
 · simp
lemma vpow_mk (u i:K)(hu:u^3=2)(hi:i^2= -1)(D:K[X])(step:RV d→RV d)
 (hs:∀v,mk D (pv u i (step v))=mk D X*mk D (pv u i v))(p:RV d)(n:Nat)(hd:0<d):
 mk D (pv u i (vPow step p n))=(mk D (pv u i p))^n:=by
 induction n with
 | zero=>simp [vPow,pv_one u i hd]
 | succ n ih=>rw [vPow,vmul_mk u i hu hi D step hs,ih,pow_succ]
lemma pv_degree (u i:K)(p:RV d):(pv u i p).degree< (d:WithBot Nat):=by
 rw [degree_lt_iff_coeff_zero]
 intro n hn
 unfold pv
 rw [finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro j _
 simp [coeff_C_mul,coeff_X_pow,show n≠j.val by omega]
lemma monicD_monic (u i:K)(D:RV d):(monicD u i D).Monic:=by
 unfold monicD;exact monic_X_pow_add (pv_degree u i D)
lemma monicD_degree (u i:K)(D:RV d):(monicD u i D).degree=(d:WithBot Nat):=by
 unfold monicD;rw [degree_add_eq_left_of_degree_lt]
 · simp
 · rw [degree_X_pow];exact pv_degree u i D
#print axioms vmul_mk
#print axioms vpow_mk
#print axioms pv_degree
end RR1296D4B2MasterRawVecProducts


