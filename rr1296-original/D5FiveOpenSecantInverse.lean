import D5FiveOpenSecant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
namespace D5FiveOpenSecantInverse
open D5FiveOpenSecant D5InitialSeed
variable {K:Type*}[Field K]
def toFive (P:Fin 5→K):Five (K:=K):=⟨P 0,P 1,P 2,P 3,P 4⟩
theorem toFive_inj {P Q:Fin 5→K}(h:toFive P=toFive Q):P=Q:=by
  funext i
  fin_cases i
  · exact congrArg Five.x1 h
  · exact congrArg Five.x2 h
  · exact congrArg Five.x3 h
  · exact congrArg Five.x4 h
  · exact congrArg Five.x5 h
theorem toFive_cubic (P:Fin 5→K):C (toFive P)=cubic P:=by simp [C,toFive,cubic,Fin.sum_univ_succ];ring
theorem toFive_B (P Q:Fin 5→K):b (toFive P) (toFive Q)=B P Q:=by simp [b,toFive,B,Fin.sum_univ_succ];ring
theorem toFive_secant (P Q:Fin 5→K):toFive (T P Q)=secant (toFive P) (toFive Q):=by
  unfold secant
  rw [toFive_B,toFive_B]
  rfl
theorem toFive_scale (P:Fin 5→K)(s:K):toFive (fun i=>s*P i)=scale s (toFive P):=rfl

theorem actual_twice (P Q:Fin 5→K)(hP:cubic P=0):
    T P (T P Q)=fun i=>(B P Q)^3*Q i:=by
  apply toFive_inj
  rw [toFive_secant,toFive_secant,toFive_scale,secant_twice (toFive P) (toFive Q)]
  · rw [toFive_B]
  · rw [toFive_cubic,hP]

theorem actual_homogeneous (P Q:Fin 5→K)(s:K):
    T P (fun i=>s*Q i)=fun i=>s^2*T P Q i:=by
  funext i
  simp [D5FiveOpenSecant.T,B,Fin.sum_univ_succ]
  ring

theorem actual_normalized_inverse (P Q Y:Fin 5→K)(s:K)(hs:s≠0)(hP:cubic P=0)
    (H:∀ i,T P Q i=s*Y i):
    T P Y=fun i=>(B P Q)^3/s^2*Q i:=by
  have EY:T P Q=fun i=>s*Y i:=funext H
  have E:=actual_twice P Q hP
  rw [EY,actual_homogeneous] at E
  funext i
  have F:=congrFun E i
  change s^2*T P Y i=(B P Q)^3*Q i at F
  field_simp
  linear_combination F
#print axioms actual_twice
#print axioms actual_normalized_inverse
end D5FiveOpenSecantInverse
