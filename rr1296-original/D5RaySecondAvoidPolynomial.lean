import D5RaySecondAvoid
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Roots
namespace D5RaySecondAvoidPolynomial
open Polynomial D5RayMove D5RaySecondAvoid
noncomputable section

def WP (Q:Fin 5→ℚ):Fin 5→ℚ[X]:=secondW (fun i=>C (Q i)) 1 X
def DP (Q:Fin 5→ℚ):ℚ[X]:=1+C ((Q 1+Q 4)*(Q 0+Q 2))*X^2
def VP (W:Fin 5→ℚ[X]):ℚ[X]:=W 1+W 3
def UP (W:Fin 5→ℚ[X]):ℚ[X]:=W 0+W 2
def SumP (W:Fin 5→ℚ[X]):ℚ[X]:=UP W+VP W
def NormP (W:Fin 5→ℚ[X]):ℚ[X]:=(UP W)^3+(VP W)^3+4*(W 4)^3

theorem eval_WP {K:Type*}[Field K][Algebra ℚ K](Q:Fin 5→ℚ)(t:K):
    (fun i=>eval₂ (algebraMap ℚ K) t (WP Q i))=secondW (fun i=>algebraMap ℚ K (Q i)) 1 t:=by
  let f:=algebraMap ℚ K
  funext i
  fin_cases i <;> simp [WP,secondW,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]

theorem actual_nonzero_guard (Q:Fin 5→ℚ)
    (hB:Q 0+Q 2≠0)(hA:Q 1+Q 3≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0):
    let W:=WP Q
    DP Q*VP W*SumP W*NormP W≠0:=by
  let K:=AlgebraicClosure ℚ
  let f:ℚ→+*K:=algebraMap ℚ K
  let q:Fin 5→K:=fun i=>f (Q i)
  have H (t:ℚ)(ht:t≠0):f t≠0:=fun h=>ht (f.injective (by simpa using h))
  have hB':q 0+q 2≠0:=by change f (Q 0)+f (Q 2)≠0;rw [←map_add];exact H _ hB
  have hv':q 1+q 4≠0:=by change f (Q 1)+f (Q 4)≠0;rw [←map_add];exact H _ hv
  have hK':(q 0+q 2)*(q 0-q 2)^2+(q 1+q 4)*(q 1-q 4)^2≠0:=by
    dsimp [q]
    rw [←map_add,←map_sub,←map_pow,←map_mul,←map_add,←map_sub,←map_pow,←map_mul,←map_add]
    exact H _ hK
  let v:K:=(q 1+q 4)*(q 0+q 2)
  have hvB:v≠0:=mul_ne_zero hv' hB'
  obtain ⟨d,hd⟩:=IsAlgClosed.exists_pow_nat_eq (-(1:K)/v) (n:=2) (by decide)
  have hD:(1:K)^2+v*d^2=0:=by rw [one_pow,hd,mul_comm v,div_mul_cancel₀ _ hvB];ring
  obtain ⟨hS,hN⟩:=second_geometric_good q 1 d hB' hv' hK' (Or.inl one_ne_zero) hD (by norm_num)
  let W:=WP Q
  have EQ:=eval_WP (K:=K) Q d
  change (fun i=>eval₂ f d (W i))=secondW q 1 d at EQ
  have HDp:DP Q≠0:=by
    intro E
    have E0:=congrArg (eval 0) E
    simp [DP] at E0
  have HV:VP W≠0:=by
    intro E
    have E0:=congrArg (eval 0) E
    have H0: (fun i=>eval 0 (W i))=secondW Q 1 0:=by
      simpa only [W,eval₂_id,Algebra.algebraMap_self,RingHom.id_apply] using eval_WP (K:=ℚ) Q 0
    simp only [VP,eval_add,eval_zero] at E0
    rw [congrFun H0 1,congrFun H0 3] at E0
    apply hA
    simpa [secondW] using E0
  have HS:SumP W≠0:=by
    intro E
    have E0:=congrArg (eval₂ f d) E
    simp only [SumP,UP,VP,eval₂_add,eval₂_zero] at E0
    apply hS
    unfold finalU finalV
    rw [←EQ]
    exact E0
  have HN:NormP W≠0:=by
    intro E
    have E0:=congrArg (eval₂ f d) E
    simp only [NormP,UP,VP,eval₂_add,eval₂_mul,eval₂_pow,eval₂_zero] at E0
    apply hN
    unfold finalNormGuard finalU finalV
    rw [←EQ]
    simpa using E0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero HDp HV) HS) HN
#print axioms actual_nonzero_guard
end
end D5RaySecondAvoidPolynomial
