import D6ActualJbaseCubRing
import D6ActualFin16Map
set_option linter.all false
namespace D6ActualJbase
open Polynomial AdjoinRoot
variable {A : Type*} [CommRing A] [Nontrivial A]
abbrev CubicTowerBase (A : Type*) [CommRing A] [Nontrivial A] := AdjoinRoot (cubicMod (K:=A))
noncomputable def GenEmb {B : Type*} [CommRing B] (d : B) : B →+* Quad B d := algebraMap _ _
def GenX {B : Type*} [CommRing B] (d : B) : Quad B d := ⟨0,1⟩
theorem genX_square {B : Type*} [CommRing B] (d : B) :
  GenX d^2=GenEmb d d := by ext <;> simp [GenX,GenEmb,pow_two,QuadraticAlgebra.algebraMap_eq]
theorem real_cubic_root : (root (cubicMod (K:=A)))^3=(2:CubicTowerBase A) := by
  have h := eval₂_root (cubicMod (K:=A))
  unfold cubicMod at h ⊢
  rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C,sub_eq_zero] at h
  have h2 : of ((X:A[X])^3-C 2) (2:A) = (2:AdjoinRoot ((X:A[X])^3-C 2)) := by
    simpa only [one_add_one_eq_two,map_one] using (map_add (of ((X:A[X])^3-C 2)) (1:A) 1)
  exact h.trans h2
#print axioms genX_square
#print axioms real_cubic_root
end D6ActualJbase

