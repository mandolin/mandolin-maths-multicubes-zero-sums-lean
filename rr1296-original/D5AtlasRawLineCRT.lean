import D5ActualPadicCRT
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
namespace D5AtlasRawLineCRT
open Polynomial D5ActualPadicCRT D5ActualCommonScale
variable {n:ℕ}

/-- Actual integral one-variable Bézout relation certifies no
    simultaneous zero at any prime not dividing its constant. -/
theorem no_common_root (p:ℕ)[Fact p.Prime](f g:Fin n→ℤ[X])(R:ℤ)
    (h:∑ i,g i*f i=C R)(hR:(R:ZMod p)≠0)(t:ℤ):
    ∃ i,eval₂ (Int.castRingHom (ZMod p)) (t:ZMod p) (f i)≠0:=by
  by_contra! E
  have H:=congrArg (eval₂RingHom (Int.castRingHom (ZMod p)) (t:ZMod p)) h
  simp only [map_sum,map_mul] at H
  change (∑ i,eval₂ (Int.castRingHom (ZMod p)) (t:ZMod p) (g i)*eval₂ (Int.castRingHom (ZMod p)) (t:ZMod p) (f i))=eval₂ (Int.castRingHom (ZMod p)) (t:ZMod p) (C R) at H
  simp only [eval₂_C,E,mul_zero,Finset.sum_const_zero] at H
  exact hR H.symm

/-- One t works simultaneously for the finite bad prime list; t
    may still vary over the entire CRT progression for char0 guards. -/
theorem one_line_residue (ps:List PrimePlace)(hn:ps.Nodup)(r:PrimePlace→ℕ):
    ∃ t M:ℕ,M≠0∧∀ j:ℕ,∀ p∈ps,
      (t+M*j)≡r p [MOD p.val]:=by
  obtain ⟨t,ht⟩:=crt_places ps hn (fun _=>1) r
  let M:ℕ:=(ps.map (fun p=>p.val)).prod
  refine ⟨t,M,?_,?_⟩
  · apply List.prod_ne_zero
    intro hz
    obtain ⟨p,_,hp⟩:=List.mem_map.mp hz
    exact p.property.ne_zero hp
  · intro j p hp
    have hM:p.val∣M:=member_dvd_prod _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    have hMj:(M*j)≡0 [MOD p.val]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hM j)
    have H:t≡r p [MOD p.val]:=by simpa using ht p hp
    simpa only [add_zero] using H.add hMj
#print axioms no_common_root
#print axioms one_line_residue
end D5AtlasRawLineCRT

