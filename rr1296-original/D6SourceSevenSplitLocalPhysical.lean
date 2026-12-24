import D6SourceSevenSplitSourceRow
import D6SourceSevenSplitLocalContact
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R][IsDomain R][CharZero R]
def sourceV (W:Fin 5→R)(rho:R):R:=W 1*rho+W 3*rho
def sourceX (W:Fin 5→R)(rho:R):R:=W 0*rho-W 2*rho
def sourceY (W:Fin 5→R)(rho:R):R:=W 1*rho-W 3*rho
def sourceB (W:Fin 5→R)(rho:R):R:=W 4*rho
def splitSourceScalar (W:Fin 5→R)(lam c rho ell r:R):R:=
 let V:=sourceV W rho
 let X:=sourceX W rho
 let Y:=sourceY W rho
 let B:=sourceB W rho
 let J:=splitJ0 (splitActualD4 c V) ell
 let G:=splitG0 c V X Y
 let D:=splitActualFaceD c V X Y B ell r
 lam^28*(2*splitCoreB c V J G r D)*rho
theorem splitSourceSeed_eval_prop (W:Fin 5→R)(lam c rho ell r:R)(sh:Fin 8→R[X])
 (hU:W 0+W 2= -c^2*(W 1+W 3))(hW:cube W=0)
 (hc:c≠0)(hV:sourceV W rho≠0)(hG:splitG0 c (sourceV W rho) (sourceX W rho) (sourceY W rho)≠0)(j:Fin 5):
 (faceSeedRow (splitPolyRow lam (splitSourceRow W c rho ell r) sh) j).eval 0=splitSourceScalar W lam c rho ell r*W j:=by
 rw [splitPolySeed_eval,splitSourceRow_eq_actual _ _ _ _ _ hU]
 have hU':W 0*rho+W 2*rho= -c^2*(W 1*rho+W 3*rho):=by linear_combination rho*hU
 have hC:cube (![W 0*rho,W 1*rho,W 2*rho,W 3*rho,W 4*rho]:Fin 5→R)=0:=by
   unfold cube at *
   simp [Fin.sum_univ_succ] at *
   linear_combination rho^3*hW
 rw [splitActualSeed_proportional c (W 0*rho) (W 1*rho) (W 2*rho) (W 3*rho) (W 4*rho) ell r hU' hc hV hG hC]
 unfold splitSourceScalar sourceV sourceX sourceY sourceB
 fin_cases j <;> simp <;> ring
noncomputable def sourceL1 (lam a b:R)(sa sb:R[X]):Fin 5→R[X]:=
 let aa:=C (lam*a)+X*sa
 let bb:=C (lam*b)+X*sb
 ![aa,-aa,bb,-bb,0]
noncomputable def sourceL2 (lam a b:R)(sa sb:R[X]):Fin 5→R[X]:=
 let aa:=C (lam*a)+X*sa
 let bb:=C (lam*b)+X*sb
 ![aa,bb,-aa,0,-bb]
theorem sourceL1_valid (lam a b:R)(sa sb:R[X]):cube (sourceL1 lam a b sa sb)=0:=by unfold sourceL1 cube;simp [Fin.sum_univ_succ];ring
theorem sourceL2_valid (lam a b:R)(sa sb:R[X]):cube (sourceL2 lam a b sa sb)=0:=by unfold sourceL2 cube;simp [Fin.sum_univ_succ];ring
theorem sourceL1_eval (lam a b:R)(sa sb:R[X])(j:Fin 5):
 (sourceL1 lam a b sa sb j).eval 0=lam*(![a,-a,b,-b,0]:Fin 5→R) j:=by fin_cases j <;> simp [sourceL1,neg_mul,mul_neg]
theorem sourceL2_eval (lam a b:R)(sa sb:R[X])(j:Fin 5):
 (sourceL2 lam a b sa sb j).eval 0=lam*(![a,b,-a,0,-b]:Fin 5→R) j:=by fin_cases j <;> simp [sourceL2,neg_mul,mul_neg]
def split1W (a b:R):Fin 5→R:=![b,-a,a,-b,0]
theorem split1W_valid (a b:R):cube (split1W a b)=0:=by unfold split1W cube;simp [Fin.sum_univ_succ];ring
theorem split1W_U (a b:R):split1W a b 0+split1W a b 2= -(1:R)^2*(split1W a b 1+split1W a b 3):=by simp [split1W] <;> ring
theorem split1_actual_local_order6 (lam rho ell r a b:R)(sh:Fin 8→R[X])(si sj sk sl:R[X])(A:Fin 5→R[X])
 (hV:sourceV (split1W a b) rho≠0)(hG:splitG0 1 (sourceV (split1W a b) rho) (sourceX (split1W a b) rho) (sourceY (split1W a b) rho)≠0)
 (hs:lam*(splitSourceScalar (split1W a b) lam 1 rho ell r)^2*(a+b)≠0)(j:Fin 5):
 X^6∣secTriple A (sourceL1 lam a b si sj) (sourceL2 lam 1 0 sk sl) (faceSeedRow (splitPolyRow lam (splitSourceRow (split1W a b) 1 rho ell r) sh)) j:=by
 apply split_n1_order6 A (sourceL1 lam a b si sj) (sourceL2 lam 1 0 sk sl) _ lam (splitSourceScalar (split1W a b) lam 1 rho ell r) a b
 · exact sourceL1_eval lam a b si sj
 · simpa only [neg_zero] using sourceL2_eval lam 1 0 sk sl
 · exact splitSourceSeed_eval_prop (split1W a b) lam 1 rho ell r sh (split1W_U a b) (split1W_valid a b) one_ne_zero hV hG
 · exact sourceL1_valid _ _ _ _ _
 · exact sourceL2_valid _ _ _ _ _
 · exact splitPolySeed_valid _ _ _
 · exact hs
def split0W (A:Fin 5→R):Fin 5→R:=![A 2,A 0,A 1,A 3,A 4]
theorem split0W_valid (A:Fin 5→R)(h:cube A=0):cube (split0W A)=0:=by
 unfold split0W cube at *
 simp [Fin.sum_univ_succ] at *
 linear_combination h
theorem split0_actual_local_order3 (c lam rho ell r:R)(sh:Fin 8→R[X])(si sj sk sl:R[X])(A:Fin 5→R)
 (hU:(split0W A) 0+(split0W A) 2= -c^2*((split0W A) 1+(split0W A) 3))(hA:cube A=0)
 (hc:c≠0)(hV:sourceV (split0W A) rho≠0)(hG:splitG0 c (sourceV (split0W A) rho) (sourceX (split0W A) rho) (sourceY (split0W A) rho)≠0)
 (hs:lam^6*(splitSourceScalar (split0W A) lam c rho ell r)^4*(A 2+A 1)^2*(A 1+A 0)≠0)(j:Fin 5):
 X^3∣secTriple (fun i=>C (A i)) (sourceL1 lam 1 0 si sj) (sourceL2 lam 1 0 sk sl)
   (faceSeedRow (splitPolyRow lam (splitSourceRow (split0W A) c rho ell r) sh)) j:=by
 apply split_n0_order3 (fun i=>C (A i)) (sourceL1 lam 1 0 si sj) (sourceL2 lam 1 0 sk sl) _ lam (splitSourceScalar (split0W A) lam c rho ell r) A
 · intro i;simp
 · simpa only [neg_zero] using sourceL1_eval lam 1 0 si sj
 · simpa only [neg_zero] using sourceL2_eval lam 1 0 sk sl
 · exact splitSourceSeed_eval_prop (split0W A) lam c rho ell r sh hU (split0W_valid A hA) hc hV hG
 · unfold cube at *;simp only [←map_pow,←map_sum,hA,map_zero]
 · exact sourceL1_valid _ _ _ _ _
 · exact sourceL2_valid _ _ _ _ _
 · exact splitPolySeed_valid _ _ _
 · exact hs
#print axioms splitSourceSeed_eval_prop
#print axioms split1_actual_local_order6
#print axioms split0_actual_local_order3
end AtlasD6SevenActual

