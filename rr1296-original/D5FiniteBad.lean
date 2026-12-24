import D5RationalIntegral
namespace D5FiniteBad
open D5ActualCommonScale D5RationalIntegral

noncomputable def primesThrough (B:ℕ):List PrimePlace:= (List.range (B+1)).filterMap
  fun n=>if h:n.Prime then some ⟨n,h⟩ else none

theorem mem_primesThrough (B:ℕ)(p:PrimePlace)(h:p.val≤B):p∈primesThrough B:=by
  unfold primesThrough
  apply List.mem_filterMap.mpr
  refine ⟨p.val, List.mem_range.mpr (by omega),?_⟩
  simp [p.property]

/-- A single finite enlargement contains all primes relevant to the
    finite list of rational constants and the original selected primes. -/
theorem finite_bad_enlargement (ps:List PrimePlace)(as:List ℚ):
    ∃ qs:List PrimePlace,qs.Nodup ∧ (∀ p,p∈ps→p∈qs) ∧
      ∀ p,p∉qs→∀ a,a∈as→¬p.val∣a.den:=by
  classical
  let B:= (as.map Rat.den).sum
  let qs:=(ps++primesThrough B).dedup
  refine ⟨qs,List.nodup_dedup _,?_,?_⟩
  · intro p hp
    simp [qs,hp]
  · intro p hp a ha hdiv
    have H:a.den≤B:=List.le_sum_of_mem (List.mem_map.mpr ⟨a,ha,rfl⟩)
    have H':p.val≤a.den:=Nat.le_of_dvd (Nat.pos_of_ne_zero a.den_nz) hdiv
    have HH:=mem_primesThrough B p (H'.trans H)
    apply hp
    simp [qs,HH]

theorem rational_unit_outside_num_den (p:PrimePlace)(a:ℚ)(hn:¬p.val∣a.num.natAbs)(hd:¬p.val∣a.den):
    Padic.valuation (a:LF p)=0:=by
  rw [Padic.valuation_ratCast,padicValRat,padicValInt,padicValNat.eq_zero_of_not_dvd hn,padicValNat.eq_zero_of_not_dvd hd]
  simp

#print axioms finite_bad_enlargement
#print axioms rational_unit_outside_num_den
end D5FiniteBad

