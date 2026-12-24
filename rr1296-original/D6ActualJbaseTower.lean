import D6ActualJbasePhaseData
import Mathlib.Algebra.QuadraticAlgebra.Defs
set_option linter.all false
namespace D6ActualJbase
variable {K : Type*} [CommRing K]
abbrev Quad (K : Type*) [CommRing K] (δ : K) := QuadraticAlgebra K δ 0
structure JState (K : Type*) where
  U : K
  X : K
  Y : K
  Z : K
  W : K
  E : K
def relation (s : JState K) : Prop := s.X*s.Y-s.Z*s.W=s.U*s.E
def reduce {δ : K} (s : JState (Quad K δ)) : JState K :=
  let down := fun a : Quad K δ=>s.U.re*a.re-δ*s.U.im*a.im
  ⟨s.U.re^2-δ*s.U.im^2,down s.X,down s.Y,down s.Z,down s.W,
    s.U.re*s.E.re-δ*(s.X.im*s.Y.im-s.Z.im*s.W.im)⟩
theorem reduce_relation {δ : K} (s : JState (Quad K δ)) (h : relation s) :
    relation (reduce s) := by
  have h0 := congrArg QuadraticAlgebra.re h
  have h1 := congrArg QuadraticAlgebra.im h
  simp only [QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,zero_mul,zero_add,add_zero] at h0 h1
  unfold relation reduce
  dsimp only
  linear_combination s.U.re^2*h0-δ*s.U.re*s.U.im*h1
abbrev T0 (K : Type*) [CommRing K] := Quad K (-1)
abbrev T1 (K : Type*) [CommRing K] (δ0 : K) := Quad (T0 K) (QuadraticAlgebra.C δ0)
abbrev T2 (K : Type*) [CommRing K] (δ0 δ1 : K) :=
  Quad (T1 K δ0) (QuadraticAlgebra.C (QuadraticAlgebra.C δ1))
abbrev T3 (K : Type*) [CommRing K] (δ0 δ1 δ2 : K) :=
  Quad (T2 K δ0 δ1) (QuadraticAlgebra.C (QuadraticAlgebra.C (QuadraticAlgebra.C δ2)))
abbrev T4 (K : Type*) [CommRing K] (δ0 δ1 δ2 δ3 : K) :=
  Quad (T3 K δ0 δ1 δ2) (QuadraticAlgebra.C (QuadraticAlgebra.C (QuadraticAlgebra.C (QuadraticAlgebra.C δ3))))
def reduceFive {δ0 δ1 δ2 δ3 : K} (s : JState (T4 K δ0 δ1 δ2 δ3)) : JState K :=
  reduce (reduce (reduce (reduce (reduce s))))
theorem actual_five_level_relation {δ0 δ1 δ2 δ3 : K} (s : JState (T4 K δ0 δ1 δ2 δ3))
    (h : relation s) : relation (reduceFive s) :=
  reduce_relation _ (reduce_relation _ (reduce_relation _ (reduce_relation _ (reduce_relation _ h))))
#print axioms actual_five_level_relation
end D6ActualJbase

namespace D6ActualJbase
variable {K : Type*} [CommRing K]
def qAdj {δ : K} (U : Quad K δ) (a : K) : Quad K δ :=
  ⟨a*U.re,-a*U.im⟩
def lowAfterAdj {δ : K} (U X : Quad K δ) : K := U.re*X.re-δ*U.im*X.im
theorem cofactor_lowering {δ : K} (U X : Quad K δ) (c : K) :
    (qAdj U c*X).re=c*lowAfterAdj U X := by
  simp [qAdj,lowAfterAdj] <;> ring
def normU {δ : K} (U : Quad K δ) : K := U.re^2-δ*U.im^2
def lowerFour {δ0 δ1 δ2 δ3 : K} (U : T4 K δ0 δ1 δ2 δ3) : T0 K :=
  normU (normU (normU (normU U)))
def adjFive {δ0 δ1 δ2 δ3 : K} (U : T4 K δ0 δ1 δ2 δ3) (c : K) : T4 K δ0 δ1 δ2 δ3 :=
  qAdj U (qAdj (normU U) (qAdj (normU (normU U))
    (qAdj (normU (normU (normU U))) (qAdj (lowerFour U) c))))
def readFive {δ0 δ1 δ2 δ3 : K} (X : T4 K δ0 δ1 δ2 δ3) : K :=
  X.re.re.re.re.re
theorem five_cofactor_read {δ0 δ1 δ2 δ3 : K}
    (U X : T4 K δ0 δ1 δ2 δ3) (c : K) :
    readFive (adjFive U c * X)=
      c*lowAfterAdj (lowerFour U)
        (lowAfterAdj (normU (normU (normU U))) (lowAfterAdj (normU (normU U))
          (lowAfterAdj (normU U) (lowAfterAdj U X)))) := by
  unfold readFive adjFive
  rw [cofactor_lowering,cofactor_lowering,cofactor_lowering,cofactor_lowering,cofactor_lowering]
#print axioms five_cofactor_read
end D6ActualJbase

