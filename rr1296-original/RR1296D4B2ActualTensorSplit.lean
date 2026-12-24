import RR1296D4B2ActualBinaryTensor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
namespace RR1296D4B2ActualTensorSplit
open RR1296D4B2ActualBinaryTensor
abbrev I := Fin 4→Fin 3
abbrev C := {i : I // i≠0}
variable {S : Type*} [CommRing S]
theorem actual_fourV_zero : (fourV (R:=S) (0:I))=1 := by simp [fourV,vCoeff]
noncomputable def split : (I→S) ≃ₗ[S] S×(C→S) where
  toFun x := (x 0, fun i=>x i.1 - fourV i.1 * x 0)
  invFun x := fun i => if h:i=0 then x.1 else x.2 ⟨i,h⟩+fourV i*x.1
  left_inv x := by
    funext i
    by_cases h:i=0
    · subst i; simp
    · simp [h]
  right_inv x := by
    ext
    · simp
    · rename_i i; simp [i.property]
  map_add' x y := by
    ext
    · rfl
    · simp only [Pi.add_apply,Prod.snd_add];ring
  map_smul' a x := by
    ext
    · rfl
    · simp only [Pi.smul_apply,Prod.smul_snd,smul_eq_mul,RingHom.id_apply];ring
noncomputable def selected (x : I→S) : I→S := fun i=>fourV i*x 0
theorem selected_split (x : I→S) : split (selected x)=(x 0,0) := by
  ext
  · simp [split,selected,actual_fourV_zero]
  · simp [split,selected,actual_fourV_zero]
theorem selected_image_rank_one (Y : S) : ∃ x : I→S, split (selected x)=(Y,0) := by
  refine ⟨fun _=>Y,?_⟩
  exact selected_split _
theorem actual_rank96_coordinate_equiv {K : Type*} [Field K] :
    Nonempty ((Fin 96→K) ≃ₗ[K] (Fin 16→Fin 6→K)) := by
  classical
  let e : Fin 16×Fin 6 ≃ Fin 96 := Fintype.equivOfCardEq (by simp)
  exact ⟨(LinearEquiv.funCongrLeft K K e).trans (LinearEquiv.curry K K (Fin 16) (Fin 6))⟩
#print axioms selected_split
#print axioms actual_rank96_coordinate_equiv
end RR1296D4B2ActualTensorSplit

