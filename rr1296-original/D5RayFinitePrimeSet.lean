import D5RaySelectionInterface
namespace D5RayFinitePrimeSet
/-- One finite prime set containing every divisor of every specified
    nonzero integer. Outside it all actual residues are nonzero. -/
def finiteBad (L:List ℤ):Finset ℕ:=(Finset.range ((L.map Int.natAbs).sum+7)).filter Nat.Prime

theorem all_prime (L:List ℤ):∀ p∈finiteBad L,p.Prime:=by
  intro p hp
  exact (Finset.mem_filter.mp (show p∈(Finset.range ((L.map Int.natAbs).sum+7)).filter Nat.Prime from hp)).2

theorem includes_divisor (L:List ℤ)(z:ℤ)(hz:z∈L)(hn:z≠0)(p:ℕ)(hp:p.Prime)
    (hd:p∣z.natAbs):p∈finiteBad L:=by
  have H:p≤z.natAbs:=Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
  have hz' : z.natAbs∈L.map Int.natAbs:=List.mem_map.mpr ⟨z,hz,rfl⟩
  have H2:z.natAbs≤(L.map Int.natAbs).sum:=List.le_sum_of_mem hz'
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩

theorem outside_cast_ne (L:List ℤ)(z:ℤ)(hz:z∈L)(hn:z≠0)(p:ℕ)(hp:p.Prime)
    (hS:p∉finiteBad L):(z:ZMod p)≠0:=by
  intro E
  have H:((p:ℕ):ℤ)∣z:=(ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 E
  apply hS
  exact includes_divisor L z hz hn p hp (by simpa using (Int.natAbs_dvd_natAbs.mpr H))
#print axioms includes_divisor
#print axioms outside_cast_ne
end D5RayFinitePrimeSet
