import D5AtlasRawListBezout
import D5AtlasRawLineAuto
namespace D5AtlasRawLineGroups
open Polynomial
/-- Products of one witness from every list. A single nonzero product
    is equivalent to simultaneous nonvanishing in every list. -/
theorem line_groups {j k:ℕ}(S:Finset ℕ)(hS:∀ p∈S,p.Prime)(e0:ℕ→ℕ)
    (he0:∀ p∈S,1≤e0 p)(f:Fin j→Fin k→ℤ[X])(F:ℤ[X])(hF:F≠0)
    (hgeom:∀ t:AlgebraicClosure ℚ,∀ l,∃ i,
      eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) t (f l i)≠0)
    (hend:∀ p:ℕ,∀ hp:p.Prime,p∉S→
      letI:Fact p.Prime:=⟨hp⟩
      (∀ l,∃ i,eval₂ (Int.castRingHom (ZMod p)) 0 (f l i)≠0)∨
      (∀ l,∃ i,eval₂ (Int.castRingHom (ZMod p)) 1 (f l i)≠0)):
    ∃ t:ℕ,(∀ p∈S,t≡0 [MOD p^e0 p])∧F.eval (t:ℤ)≠0∧
      ∀ p:ℕ,∀ hp:p.Prime,p∉S→
        letI:Fact p.Prime:=⟨hp⟩
        ∀ l,∃ i,eval₂ (Int.castRingHom (ZMod p)) (t:ZMod p) (f l i)≠0:=by
  classical
  let W:=Fin j→Fin k
  let n:=Fintype.card W
  let E:Fin n ≃ W:=(Fintype.equivFin W).symm
  let g:Fin n→ℤ[X]:=fun a=>∏ l,f l (E a l)
  have ev {K:Type}[Field K](t:K)(a:Fin n):
      eval₂ (Int.castRingHom K) t (g a)=∏ l,eval₂ (Int.castRingHom K) t (f l (E a l)):=by
    change eval₂RingHom (Int.castRingHom K) t (∏ l,f l (E a l))=_
    rw [map_prod]
    rfl
  have allgood {K:Type}[Field K](t:K):
      (∀ l,∃ i,eval₂ (Int.castRingHom K) t (f l i)≠0)↔
      ∃ a,eval₂ (Int.castRingHom K) t (g a)≠0:=by
    constructor
    · intro H
      choose w hw using H
      refine ⟨E.symm w,?_⟩
      rw [ev]
      simp only [Equiv.apply_symm_apply]
      exact Finset.prod_ne_zero_iff.mpr (fun l _=>hw l)
    · rintro ⟨a,H⟩ l
      refine ⟨E a l,?_⟩
      rw [ev] at H
      exact Finset.prod_ne_zero_iff.mp H l (Finset.mem_univ l)
  obtain ⟨b,R,hR,hbez⟩:=D5AtlasRawListBezout.list_integer_bezout g (fun t=>(allgood t).mp (hgeom t))
  have Hends(p:ℕ)(hp:p.Prime)(hs:p∉S)(_h:p∣R.natAbs):
      letI:Fact p.Prime:=⟨hp⟩
      (∃ a,eval₂ (Int.castRingHom (ZMod p)) 0 (g a)≠0)∨
         (∃ a,eval₂ (Int.castRingHom (ZMod p)) 1 (g a)≠0):=by
    letI:Fact p.Prime:=⟨hp⟩
    rcases hend p hp hs with H|H
    · exact Or.inl ((allgood 0).mp H)
    · exact Or.inr ((allgood 1).mp H)
  obtain ⟨t,ht,hFt,hAll⟩:=D5AtlasRawLineAuto.line_auto S hS e0 he0 g b R F hF (ne_of_gt hR) hbez Hends
  refine ⟨t,ht,hFt,?_⟩
  intro p hp hs
  letI:Fact p.Prime:=⟨hp⟩
  exact (allgood (t:ZMod p)).mpr (hAll p hp hs)
#print axioms line_groups
end D5AtlasRawLineGroups


