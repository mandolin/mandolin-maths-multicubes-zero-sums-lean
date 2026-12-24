import D6SourceSevenFacesSeed
import Mathlib.Algebra.Polynomial.Inductions
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R]
def s0 (c w r:R):Fin 5→R:=
 let t:=6*c*r
 let K:=c^6-1-4*w^3
 let D:=3*r*r
 ![-t*c*c+D-K,t+c*(D+K),-t*c*c-D+K,t-c*(D+K),2*t*w]
theorem s0_valid (c w r:R):cube (s0 c w r)=0:=by
 unfold cube s0
 simp [Fin.sum_univ_succ]
 ring
def F8 (c w r k g h y f:R):Fin 5→R:=fun j=>f*(sec (s0 c w r) (sec (![1,-1,k,-k,0]) (s0 g h y))) j
theorem F8_valid (c w r k g h y f:R):cube (F8 c w r k g h y f)=0:=by
 unfold F8
 rw [cube_smul,sec_valid, mul_zero]
 · exact s0_valid _ _ _
 · apply sec_valid
   · simp [cube,Fin.sum_univ_succ];ring
   · exact s0_valid _ _ _
structure Anchor where
 L : ℤ
 c : ℤ
 w : ℤ
 r : ℤ
 base : Fin 5→ℤ
def anchors : Fin 16→Anchor:=![⟨72, 6, 47, 1, ![5102, -30719, -5138, 30720, 47]⟩,
 ⟨72, 6, 47, 65, ![4126, -29631, -6466, 29696, 3055]⟩,
 ⟨24, -2, 15, 1, ![562, 1119, -558, -1120, -15]⟩,
 ⟨24, -2, 15, 17, ![630, 1039, -562, -1056, -255]⟩,
 ⟨72, 6, 65, 1, ![14591, -87653, -14627, 87654, 65]⟩,
 ⟨72, 6, 65, 65, ![13615, -86565, -15955, 86630, 4225]⟩,
 ⟨24, -2, 9, 1, ![121, 237, -117, -238, -9]⟩,
 ⟨24, -2, 9, 17, ![189, 157, -121, -174, -153]⟩,
 ⟨9, 6, 2, 1, ![-5324, 31088, 5036, -31080, 16]⟩,
 ⟨9, 6, 2, 2, ![-5467, 31098, 4891, -31082, 32]⟩,
 ⟨3, 1, 0, 1, ![-1, 3, -3, 1, 0]⟩,
 ⟨3, 1, 0, 2, ![0, 8, -8, 0, 0]⟩,
 ⟨72, 33, 38, 10, ![-17963950, 591822385, 17904055, -591822330, 2090]⟩,
 ⟨72, 33, 38, 2, ![-17939996, 591822231, 17928017, -591822220, 418]⟩,
 ⟨24, 1, 6, 10, ![46, -21, -51, 26, 30]⟩,
 ⟨24, 1, 6, 2, ![36, -35, -37, 36, 6]⟩]
theorem anchors_checked (i:Fin 16): (anchors i).L≠0 ∧ ∀j,(anchors i).L*(anchors i).base j=s0 (anchors i).c (anchors i).w (anchors i).r j:=by
 fin_cases i <;> constructor <;> first | decide | (intro j;fin_cases j <;> decide)
lemma eval_divX (P:R[X])(l:R): l*P.divX.eval l+P.coeff 0=P.eval l:=by
 have h:=congrArg (Polynomial.eval l) (Polynomial.X_mul_divX_add P)
 simpa only [eval_add,eval_mul,eval_X,eval_C] using h
noncomputable def A0pre (i:Fin 16)(c w r:R):Fin 5→R:=
 let A:=anchors i
 let t:=s0 (C (A.c:R)+X*C c) (C (A.w:R)+X*C w) (C (A.r:R)+X*C r)
 fun j=>(A.base j:R)+(t j).divX.eval (A.L:R)
noncomputable def A0 (i:Fin 16)(c w r:R):Fin 5→R:=
 let v:=A0pre i c w r
 ![v 1,v 2,v 0,v 3,v 4]
theorem A0pre_source (i:Fin 16)(c w r:R)(j:Fin 5):
 ((anchors i).L:R)*A0pre i c w r j=s0 ((anchors i).c+(anchors i).L*c) ((anchors i).w+(anchors i).L*w) ((anchors i).r+(anchors i).L*r) j:=by
 let A:=anchors i
 let P:=s0 (C (A.c:R)+X*C c) (C (A.w:R)+X*C w) (C (A.r:R)+X*C r) j
 have hc: P.coeff 0=s0 (A.c:R) (A.w:R) (A.r:R) j:=by
   have H: P.eval 0=s0 (A.c:R) (A.w:R) (A.r:R) j:=by fin_cases j <;> simp [P,s0]
   rw [coeff_zero_eq_eval_zero];exact H
 have hv:P.eval (A.L:R)=s0 (A.c+(A.L:R)*c) (A.w+(A.L:R)*w) (A.r+(A.L:R)*r) j:=by fin_cases j <;> simp [P,s0] <;> ring
 have hbase: (A.L:R)*(A.base j:R)=s0 (A.c:R) (A.w:R) (A.r:R) j:=by
   have h:=congrArg (Int.castRingHom R) ((anchors_checked i).2 j)
   fin_cases j <;> simpa [A,s0] using h
 have hh:=eval_divX P (A.L:R)
 rw [hc] at hh
 change (A.L:R)*((A.base j:R)+P.divX.eval (A.L:R))=_
 rw [mul_add,hbase,add_comm,←hv]
 exact hh
theorem A0_valid [IsDomain R][CharZero R](i:Fin 16)(c w r:R):cube (A0 i c w r)=0:=by
 have he:(fun j=>(anchors i).L*(A0pre i c w r j))=s0 ((anchors i).c+(anchors i).L*c) ((anchors i).w+(anchors i).L*w) ((anchors i).r+(anchors i).L*r):=funext (A0pre_source i c w r)
 have h:=congrArg cube he
 rw [cube_smul,s0_valid] at h
 have hL:((anchors i).L:R)≠0:=by exact_mod_cast (anchors_checked i).1
 have hh: cube (A0pre i c w r)=0 :=(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hL)
 unfold A0 cube at *
 simp [Fin.sum_univ_succ] at *
 linear_combination hh
#print axioms s0_valid
#print axioms F8_valid
#print axioms anchors_checked
#print axioms A0_valid
end AtlasD6SevenActual

