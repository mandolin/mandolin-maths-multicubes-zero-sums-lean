import D5FiveOpenRankBase
import D5SeedFiberProof
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Fin
namespace D5FiveOpenSecant
open D5FiveOpenRankBase Polynomial

def cubic {R:Type*}[CommRing R](P:Fin 5→R):R:=∑ i,(P i)^3
def B {R:Type*}[CommRing R](A P:Fin 5→R):R:=∑ i,(A i)^2*P i
def T {R:Type*}[CommRing R](A P:Fin 5→R):Fin 5→R:=fun i=>B A P*P i-B P A*A i

theorem A_cubic {R:Type*}[CommRing R](t:R):cubic (A t)=0:=by
  simp [cubic,A,Fin.sum_univ_succ]
  ring

theorem map_A {R S:Type*}[Ring R][Ring S](f:R→+*S)(t:R):
    (fun i=>f (A t i))=A (f t):=by
  funext i
  fin_cases i <;> simp [A,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]

theorem map_B {R S:Type*}[CommRing R][CommRing S](f:R→+*S)(P Q:Fin 5→R):
    f (B P Q)=B (fun i=>f (P i)) (fun i=>f (Q i)):=by simp [B,map_sum,map_mul,map_pow]

theorem map_T {R S:Type*}[CommRing R][CommRing S](f:R→+*S)(P Q:Fin 5→R):
    (fun i=>f (T P Q i))=T (fun i=>f (P i)) (fun i=>f (Q i)):=by
  funext i
  simp [T,map_sub,map_mul,map_B]

theorem T_cubic {R:Type*}[CommRing R](P Q:Fin 5→R)(hP:cubic P=0)(hQ:cubic Q=0):
    cubic (T P Q)=0:=by
  have H:cubic (T P Q)=(B P Q)^3*cubic Q-(B Q P)^3*cubic P:=by
    simp [cubic,T,B,Fin.sum_univ_succ]
    ring
  rw [H,hP,hQ,mul_zero,mul_zero,sub_zero]

noncomputable def PP (P:Fin 5→ℚ):Fin 5→ℚ[X]:=fun i=>C (P i)
noncomputable def AP:Fin 5→ℚ[X]:=A X
noncomputable def YP (P:Fin 5→ℚ):Fin 5→ℚ[X]:=T AP (PP P)

theorem eval_AP (t:ℚ): (fun i=>eval t (AP i))=A t:=by
  have E:=map_A (evalRingHom t) (X:ℚ[X])
  change (fun i=>eval t (AP i))=A (eval t X) at E
  simpa only [eval_X] using E

theorem eval_YP (P:Fin 5→ℚ)(t:ℚ):(fun i=>eval t (YP P i))=T (A t) P:=by
  have E:=map_T (evalRingHom t) AP (PP P)
  change (fun i=>eval t (YP P i))=T (fun i=>eval t (AP i)) (fun i=>eval t (PP P i)) at E
  rw [eval_AP] at E
  have HP:(fun i=>eval t (PP P i))=P:=by funext i;simp [PP]
  rw [HP] at E;exact E

theorem eval_bAP (P:Fin 5→ℚ)(t:ℚ):(B AP (PP P)).eval t=B (A t) P:=by
  have E:=map_B (evalRingHom t) AP (PP P)
  change eval t (B AP (PP P))=B (fun i=>eval t (AP i)) (fun i=>eval t (PP P i)) at E
  rw [eval_AP] at E
  have HP:(fun i=>eval t (PP P i))=P:=by funext i;simp [PP]
  rw [HP] at E;exact E

theorem eval_bPA (P:Fin 5→ℚ)(t:ℚ):(B (PP P) AP).eval t=B P (A t):=by
  have E:=map_B (evalRingHom t) (PP P) AP
  change eval t (B (PP P) AP)=B (fun i=>eval t (PP P i)) (fun i=>eval t (AP i)) at E
  rw [eval_AP] at E
  have HP:(fun i=>eval t (PP P i))=P:=by funext i;simp [PP]
  rw [HP] at E;exact E
#print axioms A_cubic
#print axioms T_cubic
#print axioms eval_YP
end D5FiveOpenSecant
