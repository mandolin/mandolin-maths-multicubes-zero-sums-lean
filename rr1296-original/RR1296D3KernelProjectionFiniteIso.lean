import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
namespace RR1296D3KernelProjectionFiniteIso
open CategoryTheory Limits
universe v u
variable {C : Type u} [Category C] [Preadditive C] [HasFiniteLimits C]
variable {D : Type v} [Category D] [Preadditive D] [HasFiniteLimits D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
variable {A B T : C} (f:A⟶T) (g:B⟶T)
noncomputable def diff : A ⨯ B ⟶ T := prod.fst ≫ f - prod.snd ≫ g
theorem map_first_isIso [IsIso (F.map g)] :
    IsIso (F.map (kernel.ι (diff f g) ≫ prod.fst)) := by
  let P := PreservesLimitPair.iso F A B
  let E := PreservesKernel.iso F (diff f g)
  let h : F.obj A ⟶ F.obj B := F.map f ≫ inv (F.map g)
  let L : F.obj A ⟶ F.obj (A ⨯ B) := prod.lift (𝟙 _) h ≫ P.inv
  have hl1 : L ≫ F.map (prod.fst : A ⨯ B ⟶ A)=𝟙 _ := by simp [L,P] <;> first | exact prod.lift_fst _ _ | exact prod.lift_snd _ _
  have hl2 : L ≫ F.map (prod.snd : A ⨯ B ⟶ B)=h := by simp [L,P] <;> first | exact prod.lift_fst _ _ | exact prod.lift_snd _ _
  have hc : L ≫ F.map (diff f g)=0 := by
    simp only [diff,F.map_sub,Functor.map_comp,Preadditive.comp_sub,←Category.assoc,hl1,hl2,Category.id_comp]
    simp [h,Category.assoc]
  let J : F.obj A ⟶ F.obj (kernel (diff f g)) := kernel.lift _ L hc ≫ E.inv
  have hk : J ≫ F.map (kernel.ι (diff f g))=L := by simp [J,E]
  have hrel : F.map (kernel.ι (diff f g)) ≫ F.map (prod.fst : A ⨯ B ⟶ A) ≫ F.map f =
      F.map (kernel.ι (diff f g)) ≫ F.map (prod.snd : A ⨯ B ⟶ B) ≫ F.map g := by
    have hd : F.map (diff f g) = F.map (prod.fst : A ⨯ B ⟶ A) ≫ F.map f -
        F.map (prod.snd : A ⨯ B ⟶ B) ≫ F.map g := by
      rw [diff,F.map_sub,Functor.map_comp,Functor.map_comp]
    have H := congrArg F.map (kernel.condition (diff f g))
    rw [Functor.map_comp,hd,Preadditive.comp_sub,F.map_zero,sub_eq_zero] at H
    exact H
  have hι : F.map (kernel.ι (diff f g)) = E.hom ≫ kernel.ι _ := by
    rw [←PreservesKernel.iso_inv_ι F (diff f g),Iso.hom_inv_id_assoc]
  haveI : Mono (F.map (kernel.ι (diff f g))) := by rw [hι]; infer_instance
  refine ⟨⟨J,?_,?_⟩⟩
  · rw [Functor.map_comp]
    apply (cancel_mono (F.map (kernel.ι (diff f g)))).mp
    simp only [Category.assoc,hk,Category.id_comp]
    apply (cancel_mono P.hom).mp
    apply prod.hom_ext
    · simp only [Category.assoc]
      have hp : P.hom ≫ (prod.fst : F.obj A ⨯ F.obj B ⟶ F.obj A)=F.map (prod.fst : A ⨯ B ⟶ A) := by
        rw [←PreservesLimitPair.iso_inv_fst F A B,←Category.assoc]
        simp [P]
      rw [hp,hl1,Category.comp_id]
    · simp only [Category.assoc]
      have hp : P.hom ≫ (prod.snd : F.obj A ⨯ F.obj B ⟶ F.obj B)=F.map (prod.snd : A ⨯ B ⟶ B) := by
        rw [←PreservesLimitPair.iso_inv_snd F A B,←Category.assoc]
        simp [P]
      rw [hp,hl2]
      apply (cancel_mono (F.map g)).mp
      simp [h,Category.assoc,hrel]
  · rw [Functor.map_comp,←Category.assoc,hk,hl1]
#print axioms map_first_isIso
end RR1296D3KernelProjectionFiniteIso
