import D6SourceSevenJetCut
import D6SourceSevenSplitWeightedPoly
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R]
noncomputable def realJetCut (h:Nat)(n:R)(P:R[X]):R:=jetEval h n P 0 ⟨h,by omega⟩
noncomputable def eval5 (n:R)(v:Fin 5→R[X]):Fin 5→R:=fun j=>(v j).eval n
theorem realJetCut_factor (h:Nat)(n:R)(Q:R[X]):realJetCut h n (X^h*Q)=Q.eval n:=by
 unfold realJetCut
 rw [jet_cut_mul_pow]
 simp
theorem eval5_sec (n:R)(A W:Fin 5→R[X]):
 eval5 n (sec A W)=sec (eval5 n A) (eval5 n W):=funext (map_sec (evalRingHom n) A W)
theorem local_first_cut_eval_exact (k:Nat)(n:R)(A L1 L2 W q:Fin 5→R[X])
 (hq:sec L2 W=fun j=>X^k*q j)(j:Fin 5):
 (secTriple A L1 L2 (fun j=>X^3*W j) j).eval n =
 n^(24+4*k)*sec (eval5 n A) (sec (eval5 n L1) (fun i=>realJetCut k n (sec L2 W i))) j:=by
 rw [local_first_cut A L1 L2 W q X k hq]
 have hc:(fun i=>realJetCut k n (sec L2 W i))=eval5 n q:=by funext i;rw [hq];exact realJetCut_factor _ _ _
 rw [hc]
 change (X^(24+4*k)*sec A (sec L1 q) j).eval n=_
 rw [eval_mul,eval_pow,eval_X]
 congr 1
 have he:eval5 n (sec A (sec L1 q))=sec (eval5 n A) (sec (eval5 n L1) (eval5 n q)):=by rw [eval5_sec,eval5_sec]
 exact congrFun he j
theorem local_seed_cut_eval_exact (k:Nat)(n:R)(A L1 L2 W q:Fin 5→R[X]) (hq:W=fun j=>X^k*q j)(j:Fin 5):
 (secTriple A L1 L2 W j).eval n=n^(8*k)*secTriple (eval5 n A) (eval5 n L1) (eval5 n L2) (fun i=>realJetCut k n (W i)) j:=by
 rw [local_seed_cut A L1 L2 W q X k hq]
 have hc:(fun i=>realJetCut k n (W i))=eval5 n q:=by funext i; rw [hq];exact realJetCut_factor _ _ _
 rw [hc]
 change (X^(8*k)*secTriple A L1 L2 q j).eval n=_
 rw [eval_mul,eval_pow,eval_X]
 congr 1
 unfold secTriple
 have he:eval5 n (sec A (sec L1 (sec L2 q)))=sec (eval5 n A) (sec (eval5 n L1) (sec (eval5 n L2) (eval5 n q))):=by rw [eval5_sec,eval5_sec,eval5_sec]
 exact congrFun he j
theorem local_second_cut_eval_exact (k:Nat)(n:R)(A L1 L2 W q:Fin 5→R[X]) (hq:sec L1 (sec L2 W)=fun j=>X^k*q j)(j:Fin 5):
 (secTriple A L1 L2 W j).eval n=n^(2*k)*sec (eval5 n A) (fun i=>realJetCut k n (sec L1 (sec L2 W) i)) j:=by
 rw [local_second_cut A L1 L2 W q X k hq]
 have hc:(fun i=>realJetCut k n (sec L1 (sec L2 W) i))=eval5 n q:=by funext i; rw [hq];exact realJetCut_factor _ _ _
 rw [hc]
 change (X^(2*k)*sec A q j).eval n=_
 rw [eval_mul,eval_pow,eval_X]
 congr 1
 exact congrFun (eval5_sec n A q) j
theorem local_final_cut_eval_exact (k:Nat)(n:R)(W:Fin 5→R[X])(hw:∀j,X^k∣W j)(j:Fin 5):
 (W j).eval n=n^k*realJetCut k n (W j):=by
 rcases hw j with ⟨q,hq⟩
 rw [hq,realJetCut_factor,eval_mul,eval_pow,eval_X]
theorem local_first_cut_eval_dvd (k:Nat)(n:R)(A L1 L2 W:Fin 5→R[X])
 (hd:∀j,X^k∣sec L2 W j)(j:Fin 5):
 (secTriple A L1 L2 (fun j=>X^3*W j) j).eval n =
 n^(24+4*k)*sec (eval5 n A) (sec (eval5 n L1) (fun i=>realJetCut k n (sec L2 W i))) j:=by
 classical
 choose q hq using hd
 exact local_first_cut_eval_exact k n A L1 L2 W q (funext hq) j
theorem local_seed_cut_eval_dvd (k:Nat)(n:R)(A L1 L2 W:Fin 5→R[X])(hd:∀j,X^k∣W j)(j:Fin 5):
 (secTriple A L1 L2 W j).eval n=n^(8*k)*secTriple (eval5 n A) (eval5 n L1) (eval5 n L2) (fun i=>realJetCut k n (W i)) j:=by
 classical
 choose q hq using hd
 exact local_seed_cut_eval_exact k n A L1 L2 W q (funext hq) j
theorem local_second_cut_eval_dvd (k:Nat)(n:R)(A L1 L2 W:Fin 5→R[X]) (hd:∀j,X^k∣sec L1 (sec L2 W) j)(j:Fin 5):
 (secTriple A L1 L2 W j).eval n=n^(2*k)*sec (eval5 n A) (fun i=>realJetCut k n (sec L1 (sec L2 W) i)) j:=by
 classical
 choose q hq using hd
 exact local_second_cut_eval_exact k n A L1 L2 W q (funext hq) j
theorem realJetCut_zero (n:R)(Q:R[X]):realJetCut 0 n Q=Q.eval n:=by simpa using realJetCut_factor 0 n Q
theorem local_stripped_seed_eval_exact (n:R)(A L1 L2 W Wstr:Fin 5→R[X])(hq:W=fun j=>X^3*Wstr j)(j:Fin 5):
 (secTriple A L1 L2 W j).eval n=n^24*secTriple (eval5 n A) (eval5 n L1) (eval5 n L2) (fun i=>realJetCut 0 n (Wstr i)) j:=by
 rw [local_seed_cut A L1 L2 W Wstr X 3 hq]
 simp only [realJetCut_zero]
 change (X^(8*3)*secTriple A L1 L2 Wstr j).eval n=_
 rw [eval_mul,eval_pow,eval_X]
 congr 1
 have he:eval5 n (secTriple A L1 L2 Wstr)=secTriple (eval5 n A) (eval5 n L1) (eval5 n L2) (eval5 n Wstr):=by unfold secTriple;rw [eval5_sec,eval5_sec,eval5_sec]
 exact congrFun he j
#print axioms local_first_cut_eval_exact
#print axioms local_seed_cut_eval_exact
#print axioms local_second_cut_eval_exact
#print axioms local_final_cut_eval_exact
end AtlasD6SevenActual

