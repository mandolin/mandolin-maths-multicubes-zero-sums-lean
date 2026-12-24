import D5AtlasRawUniformComplete
import D5ActualCommonScale
import D5PadicSplitUnits
namespace D5AtlasRawFiniteS0Complete
open D5AtlasRawSmallCompact D5AtlasRawUniformS0 D5AtlasRawUniformComplete
open D5AtlasRawLocalRecLaw D5ActualCommonScale
/-- Uniform finite bound across the entire finite place set, not merely
a separate target-dependent bound for each place. External local index
only at p=2 or 3. -/
theorem finite_uniform (ps:Finset PrimePlace)
    (law:∀ p∈ps,p.val=2∨p.val=3→IndexLaw p.val):
    ∃ N:ℕ,∀ p∈ps,∀ P∈targets (p:=p.val),good P N:=by
  classical
  have E:∀ p:{q:PrimePlace // q∈ps},∃ n:ℕ,∀ P∈targets (p:=p.val.val),good P n:=by
    intro p
    exact uniform_of_index (p:=p.val.val) (law p.val p.property)
  choose n hn using E
  let N:ℕ:=Finset.univ.sup n
  refine ⟨N,?_⟩
  intro p hp P hP
  let q:{q:PrimePlace // q∈ps}:=⟨p,hp⟩
  exact good_mono P (n q) N (Finset.le_sup (Finset.mem_univ q)) (hn q P hP)

/-- Exact same original ordered integer target P at every local place.
The Bezout witness is the standard equivalent of global primitive gcd=1,
not an arbitrary local normalizing scale. -/
theorem integer_primitive (p:PrimePlace)(P b:Fin 5→ℤ)
    (hC:∑ i,P i^3=0)(hB:∑ i,b i*P i=1):
    (fun i=>(P i:ℤ_[p.val]))∈targets (p:=p.val):=by
  let f:ℤ→+*ℤ_[p.val]:=Int.castRingHom _
  let g:ℤ_[p.val]→+*ZMod p.val:=PadicInt.toZMod
  refine ⟨?_,?_⟩
  · have E:=congrArg f hC
    simpa [cubic,f,map_sum,map_pow] using E
  · have H:∃ i:Fin 5,g (f (P i))≠0:=by
      by_contra! H
      have E:=congrArg (g.comp f) hB
      simp only [map_sum,map_mul,map_one,RingHom.comp_apply,H,mul_zero,Finset.sum_const_zero] at E
      exact zero_ne_one E
    obtain ⟨i,hi⟩:=H
    exact ⟨i,PadicInt.isUnit_iff.mp (D5PadicSplitUnits.unit_of_residue_ne_zero (f (P i)) hi)⟩
/-- One finite S0 uniform modulus-bound for all seven original-scale
quantities, simultaneously applicable to any fixed primitive integer P.
Actual local witnesses follow by opening good; subsequent global CRT
and ray selection remain the separately proved/conditional gates. -/
theorem same_target_finite_uniform (ps:Finset PrimePlace)
    (law:∀ p∈ps,p.val=2∨p.val=3→IndexLaw p.val):
    ∃ N:ℕ,∀ (P b:Fin 5→ℤ),(∑ i,P i^3=0)→(∑ i,b i*P i=1)→
      ∀ p∈ps,good (fun i=>(P i:ℤ_[p.val])) N:=by
  obtain ⟨N,H⟩:=finite_uniform ps law
  exact ⟨N,fun P b hC hB p hp=>H p hp _ (integer_primitive p P b hC hB)⟩
#print axioms finite_uniform
#print axioms integer_primitive
#print axioms same_target_finite_uniform
end D5AtlasRawFiniteS0Complete
