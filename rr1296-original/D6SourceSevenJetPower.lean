import D6SourceSevenMacro
import Mathlib.LinearAlgebra.Matrix.Notation
set_option linter.all false
namespace AtlasD6SevenActual
open Matrix Finset
variable {R:Type*}[CommRing R]
def jetX (h:Nat)(n:R):Matrix (Fin (h+1)) (Fin (h+1)) R:=
 fun i j => (if i.val+1=j.val then 1 else 0)+(if i=j ∧ j.val=h then n else 0)
lemma jet_mul_entry {h:Nat}(n:R)(A:Matrix (Fin (h+1)) (Fin (h+1)) R)(i j:Fin (h+1)):
 (A*jetX h n) i j=(if hj:j.val=0 then 0 else A i ⟨j.val-1,by omega⟩)+(if j.val=h then A i j*n else 0):=by
 rw [Matrix.mul_apply]
 unfold jetX
 simp_rw [mul_add,Finset.sum_add_distrib]
 congr 1
 · by_cases hj:j.val=0
   · simp [hj]
   · let t:Fin (h+1):=⟨j.val-1,by omega⟩
     rw [dif_neg hj]
     change (∑ a:Fin (h+1),A i a*(if a.val+1=j.val then 1 else 0))=A i t
     rw [Finset.sum_eq_single t]
     · simp [t,show j.val-1+1=j.val by omega]
     · intro a ha hne
       have hne':¬a.val+1=j.val:=by intro e;apply hne;apply Fin.ext;change a.val=j.val-1;omega
       simp [hne']
     · simp
 · by_cases hj:j.val=h
   · rw [if_pos hj]
     simp [hj, mul_ite, Finset.sum_ite_eq',Finset.mem_univ]
   · simp [hj]
theorem jet_pow_row (h:Nat)(n:R)(k:Nat)(j:Fin (h+1)):
 ((jetX h n)^k) 0 j =
 if j.val<h then (if k=j.val then 1 else 0) else if h≤k then n^(k-h) else 0:=by
 induction k generalizing j with
 | zero =>
   rw [pow_zero]
   by_cases hj:j.val<h
   · simp [hj,Matrix.one_apply,Fin.ext_iff]
   · have hjh:j.val=h:=by omega
     by_cases hh:h=0
     · simp [hj,hjh,hh,Matrix.one_apply,Fin.ext_iff]
     · simp [hj,hjh,show ¬h≤0 by omega,Matrix.one_apply,Fin.ext_iff,hh,Ne.symm hh]
 | succ k ih =>
   rw [pow_succ,jet_mul_entry]
   by_cases hj:j.val<h
   · rw [if_pos hj,if_neg (show j.val≠h by omega),add_zero]
     by_cases hj0:j.val=0
     · simp [hj0]
     · rw [dif_neg hj0,ih]
       have hp:j.val-1<h:=by omega
       simp [hp,show (k=j.val-1)↔(k+1=j.val) by omega]
   · have je:j.val=h:=by omega
     rw [if_neg hj,if_pos je,ih j,if_neg hj]
     by_cases hh:h=0
     · simp [je,hh,pow_succ]
     · have hj0:j.val≠0:=by omega
       rw [dif_neg hj0,ih]
       have hp:j.val-1<h:=by omega
       rw [if_pos hp]
       by_cases hk:h≤k
       · have hne:k≠j.val-1:=by omega
         simp [hk,hne,show h≤k+1 by omega,show k+1-h=k-h+1 by omega,pow_succ]
       · by_cases hk':h≤k+1
         · have he:k=j.val-1:=by omega
           rw [if_neg hk,if_pos hk',if_pos he]
           simp [show k+1-h=0 by omega]
         · have hne:k≠j.val-1:=by omega
           simp [hk,hk',hne]
#print axioms jet_mul_entry
#print axioms jet_pow_row
end AtlasD6SevenActual


