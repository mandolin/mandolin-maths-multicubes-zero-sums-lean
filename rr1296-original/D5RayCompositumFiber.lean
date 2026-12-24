import D5RayActualGroup
import Mathlib.FieldTheory.Normal.Basic
namespace D5RayCompositumFiber
open D5RaySigned D5RayActualGroup D5RayOrbit
variable {E M:Type*}[Field E][Field M][CharZero M][Algebra E M]
variable {B A:Type*}[Group B][CommGroup A]
/-- Lift correction words to the actual ambient automorphism group. The
restriction into the actual six-root automorphism group need not be
faithful. All words are commutators, so they preserve any other abelian
image of the ambient group. -/
theorem ambient_abelian_fiber (D:Data E M)(π:B→*Aut E M)(f:B→*A)(g h:B)
    (hh:threeCycle (encode D (π h))):
    ∃k:B,f k=f g∧admissible (encode D (π k)) ∧
      ∀i,iterHom (π k).toRingHom (orbitLen (encode D (π k)) i) (D.rho i)=D.rho i:=by
  let C (a b:B):B:=a*b*a⁻¹*b⁻¹
  let J (a b:B):B:=a*b*a⁻¹
  have hC(a b:B):f (C a b)=1:=by simp [C,map_mul,map_inv]
  have hCπ(a b:B):π (C a b)=commAuto (π a) (π b):=by simp [C,commAuto,map_mul,map_inv]
  have hJπ(a b:B):π (J a b)=conjAuto (π a) (π b):=by simp [J,conjAuto,map_mul,map_inv]
  have hLift:∃k:B,f k=f g∧admissible (encode D (π k)):=by
    rcases finite_correction (encode D (π h)) (encode D (π g)) hh with H|H|H
    · exact ⟨g,rfl,H⟩
    · refine ⟨g*C h (J h g),by rw [map_mul,hC,mul_one],?_⟩
      rw [map_mul,hCπ,hJπ,encode_mul,encode_comm,encode_conj]
      exact H
    · refine ⟨g*C h (J (h*h) g),by rw [map_mul,hC,mul_one],?_⟩
      rw [map_mul,hCπ,hJπ,map_mul,encode_mul,encode_comm,encode_conj,encode_mul]
      exact H
  obtain ⟨k,hf,hk⟩:=hLift
  exact ⟨k,hf,hk,fun i=>admissible_fixed_root (π k).toRingHom D.rho _ hk (fun i=>(encode_spec D (π k) i).2) i⟩
variable {R L:Type*}[Field R][Field L][Algebra E R][Algebra E L]
  [Algebra M L][Algebra R L][IsScalarTower E M L][IsScalarTower E R L]
  [Normal E M][Normal E R][Normal E L]
/-- Actual common normal extension, including the true compositum MR.
One chooses any lift of the requested ray-class automorphism, then adjusts
that single automorphism by commutator words in Gal(L/E), preserving its
restriction to R and attaining an admissible restriction to M. This
bypasses the separate intersection compatibility proof entirely. The
abelian Artin isomorphism is an explicit input, not an asserted CFT proof. -/
theorem common_normal_ray_fiber (D:Data E M)
    (artin:Aut E R≃*A)(r:Aut E R)
    (ht:∀i j:Fin 3,∃g:Aut E M,g (D.tau i)=D.tau j):
    ∃k:Aut E L,(AlgEquiv.restrictNormalHom R) k=r ∧
      admissible (encode D ((AlgEquiv.restrictNormalHom M) k)) ∧
      ∀i,iterHom ((AlgEquiv.restrictNormalHom M) k).toRingHom
        (orbitLen (encode D ((AlgEquiv.restrictNormalHom M) k)) i) (D.rho i)=D.rho i:=by
  let π:Aut E L→*Aut E M:=AlgEquiv.restrictNormalHom M
  let ψ:Aut E L→*Aut E R:=AlgEquiv.restrictNormalHom R
  have hs:Function.Surjective ψ:=AlgEquiv.restrictNormalHom_surjective L
  obtain ⟨g,hg⟩:=hs r
  obtain ⟨hM,hHM⟩:=transitive_threecycle D ht
  have hsM:Function.Surjective π:=AlgEquiv.restrictNormalHom_surjective L
  obtain ⟨h,hh⟩:=hsM hM
  have hH:threeCycle (encode D (π h)):=by rw [hh];exact hHM
  obtain ⟨k,hf,hk,hfix⟩:=ambient_abelian_fiber D π (artin.toMonoidHom.comp ψ) g h hH
  refine ⟨k,artin.injective ?_,hk,hfix⟩
  change artin (ψ k)=artin r
  change artin (ψ k)=artin (ψ g) at hf
  exact hf.trans (congrArg artin hg)
#print axioms ambient_abelian_fiber
#print axioms common_normal_ray_fiber
end D5RayCompositumFiber

