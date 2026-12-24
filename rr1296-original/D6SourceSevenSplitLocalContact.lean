import D6SourceSevenSplitWeightedPoly
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R][IsDomain R][CharZero R]
theorem eval_sec (A W:Fin 5→R[X])(j:Fin 5):
 (sec A W j).eval 0=sec (fun k=>(A k).eval 0) (fun k=>(W k).eval 0) j:=map_sec (evalRingHom 0) A W j
theorem split_n1_eval_contact (L1 L2 W:Fin 5→R[X])(lam s a b:R)
 (hL1:∀i,(L1 i).eval 0=lam*(![a,-a,b,-b,0]:Fin 5→R) i)
 (hL2:∀i,(L2 i).eval 0=lam*(![1,0,-1,0,0]:Fin 5→R) i)
 (hW:∀i,(W i).eval 0=s*(![b,-a,a,-b,0]:Fin 5→R) i)(j:Fin 5):
 (sec L2 W j).eval 0=(lam*s^2*(a+b))*(L1 j).eval 0:=by
 rw [eval_sec,funext hL2,funext hW,sec_scale_left,split_slot1_axis,hL1]
 -- all exact at zero, no division by lam
 fin_cases j <;> simp <;> ring
theorem split_n1_order6 (A L1 L2 W:Fin 5→R[X])(lam s a b:R)
 (hL1:∀i,(L1 i).eval 0=lam*(![a,-a,b,-b,0]:Fin 5→R) i)
 (hL2:∀i,(L2 i).eval 0=lam*(![1,0,-1,0,0]:Fin 5→R) i)
 (hW:∀i,(W i).eval 0=s*(![b,-a,a,-b,0]:Fin 5→R) i)
 (h1:cube L1=0)(h2:cube L2=0)(hW0:cube W=0)
 (hc:lam*s^2*(a+b)≠0)(j:Fin 5):
 X^6∣secTriple A L1 L2 W j:=by
 classical
 have hd:∀j,X^3∣sec L1 (sec L2 W) j:=
  sec_contact_from_eval L1 (sec L2 W) (lam*s^2*(a+b)) hc h1 (sec_valid _ _ h2 hW0)
  (split_n1_eval_contact L1 L2 W lam s a b hL1 hL2 hW)
 choose q hq using hd
 rw [local_second_cut A L1 L2 W q X 3 (funext hq)]
 exact ⟨sec A q j,rfl⟩
theorem split_n0_eval_contact (A L1 L2 W:Fin 5→R[X])(lam s:R)(a:Fin 5→R)
 (hA:∀i,(A i).eval 0=a i)
 (hL1:∀i,(L1 i).eval 0=lam*(![1,-1,0,0,0]:Fin 5→R) i)
 (hL2:∀i,(L2 i).eval 0=lam*(![1,0,-1,0,0]:Fin 5→R) i)
 (hW:∀i,(W i).eval 0=s*(![a 2,a 0,a 1,a 3,a 4]:Fin 5→R) i)(j:Fin 5):
 (sec L1 (sec L2 W) j).eval 0=(lam^6*s^4*(a 2+a 1)^2*(a 1+a 0))*(A j).eval 0:=by
 rw [eval_sec,funext hL1]
 have he:(fun j=>(sec L2 W j).eval 0)=sec (fun i=>(L2 i).eval 0) (fun i=>(W i).eval 0):=funext (eval_sec L2 W)
 rw [he,funext hL2,funext hW,sec_scale_left,sec_scale_left,sec_scale_right,split_slot0_axis,hA]
 ring
theorem split_n0_order3 (A L1 L2 W:Fin 5→R[X])(lam s:R)(a:Fin 5→R)
 (hA:∀i,(A i).eval 0=a i)
 (hL1:∀i,(L1 i).eval 0=lam*(![1,-1,0,0,0]:Fin 5→R) i)
 (hL2:∀i,(L2 i).eval 0=lam*(![1,0,-1,0,0]:Fin 5→R) i)
 (hW:∀i,(W i).eval 0=s*(![a 2,a 0,a 1,a 3,a 4]:Fin 5→R) i)
 (h0:cube A=0)(h1:cube L1=0)(h2:cube L2=0)(hW0:cube W=0)
 (hc:lam^6*s^4*(a 2+a 1)^2*(a 1+a 0)≠0)(j:Fin 5):
 X^3∣secTriple A L1 L2 W j:=by
 unfold secTriple
 exact sec_contact_from_eval A (sec L1 (sec L2 W)) _ hc h0 (sec_valid _ _ h1 (sec_valid _ _ h2 hW0))
   (split_n0_eval_contact A L1 L2 W lam s a hA hL1 hL2 hW) j
#print axioms split_n1_eval_contact
#print axioms split_n1_order6
#print axioms split_n0_eval_contact
#print axioms split_n0_order3
end AtlasD6SevenActual

