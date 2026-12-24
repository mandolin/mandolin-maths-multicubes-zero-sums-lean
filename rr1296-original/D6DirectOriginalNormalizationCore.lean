import D6DirectOriginalDenseCore
namespace D6DirectOriginalNormalizationCore
open D6DirectListSum RR1296D3DenseCancellation
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
theorem sumR_map_sub (js:List Nat)(f g:Nat→K):
 sumR (js.map (fun j=>f j-g j))=sumR (js.map f)-sumR (js.map g):=by
 induction js with
 | nil=>simp only [List.map_nil,sumR];grind
 | cons j js ih=>simp only [List.map_cons,sumR,ih];grind
theorem sumR_range_trim (lo n:Nat)(f:Nat→K)
 (hz:∀j:Nat,lo≤j→j<lo+n→f j=0):
 sumR ((List.range (lo+n)).map f)=sumR ((List.range lo).map f):=by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw [show lo+Nat.succ n=lo+n+1 by omega,sumR_range_succ]
   have h0:f (lo+n)=0:=hz _ (by omega) (by omega)
   have h1:=ih (by intro j hj hk;exact hz j hj (by omega))
   rw [h1,h0]
   grind
theorem prefix_difference_zero (lo n:Nat)(A x y:Nat→K)
 (hx:sumR ((List.range (lo+n)).map (fun j=>A j*x j))=0)
 (hy:sumR ((List.range (lo+n)).map (fun j=>A j*y j))=0)
 (hfree:∀j:Nat,lo≤j→j<lo+n→x j=y j):
 sumR ((List.range lo).map (fun j=>A j*(x j-y j)))=0:=by
 let f:=fun j=>A j*(x j-y j)
 have H:sumR ((List.range (lo+n)).map f)=0:=by
   rw [sumR_congr (List.range (lo+n)) f (fun j=>A j*x j-A j*y j) (by intro j hj;unfold f;grind),sumR_map_sub,hx,hy]
   grind
 have T:=sumR_range_trim lo n f (by intro j hj hk;unfold f;rw [hfree j hj hk];grind)
 exact T.symm.trans H
#print axioms sumR_map_sub
#print axioms sumR_range_trim
#print axioms prefix_difference_zero
end D6DirectOriginalNormalizationCore

