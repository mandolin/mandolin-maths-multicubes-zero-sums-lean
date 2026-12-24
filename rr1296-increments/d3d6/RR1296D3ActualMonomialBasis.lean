import RR1296D3ActualFiberCardinality
namespace RR1296D3ActualMonomialBasis
open D3Isolated RR1296D3Bridge
def admissibleMonomial (n : Nat) := {p : Nat×Nat // p.2<3 ∧ p.1+2*p.2≤n}
theorem actual_monomial_mem (n a b : Nat) (hn : 4≤n) :
    (a,b) ∈ rrMonomials n ↔ b<3 ∧ a+2*b≤n := by
  unfold rrMonomials
  simp only [List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨b',hb',a',ha',rfl,rfl⟩
    omega
  · rintro ⟨hb,ha⟩
    exact ⟨b,hb,a,by omega,rfl,rfl⟩
theorem actual_monomials_nodup (n : Nat) : (rrMonomials n).Nodup := by
  rw [rrMonomials,List.nodup_flatMap]
  constructor
  · intro b hb
    apply (List.nodup_map_iff (f:=fun a : Nat => (a,b)) ?_).mpr
    · exact List.nodup_range
    · intro a c h
      exact congrArg Prod.fst h
  · apply List.Pairwise.imp _ List.nodup_range
    intro a b hab
    intro p hp hq
    rcases List.mem_map.mp hp with ⟨i,hi,he⟩
    rcases List.mem_map.mp hq with ⟨j,hj,hf⟩
    exact hab (congrArg Prod.snd (he.trans hf.symm))
theorem actual_monomials_length (n : Nat) (hn : 4≤n) :
    (rrMonomials n).length=rrColumnCount n := by
  simp [rrMonomials,List.range_succ,List.flatMap_append,rrColumnCount]
  omega
theorem actual_rrN_bound (b : RRLabel) : 4≤rrN b := by
  change 4 ≤ 6 + (11 + Multicubes.rrWeight b) / 3
  omega
theorem pickedMonomial_admissible (b : RRLabel) (j : Fin (rrColumnCount (rrN b))) :
    (pickedMonomial b j).2<3 ∧ (pickedMonomial b j).1+2*(pickedMonomial b j).2≤rrN b := by
  have hn := actual_rrN_bound b
  have hj : j.val < (rrMonomials (rrN b)).length := by
    rw [actual_monomials_length _ hn]
    exact j.isLt
  have hm : pickedMonomial b j ∈ rrMonomials (rrN b) := by
    unfold pickedMonomial
    change ((rrMonomials (rrN b))[j.val]?).getD (0,0) ∈ rrMonomials (rrN b)
    rw [List.getElem?_eq_getElem hj]
    exact List.getElem_mem hj
  apply (actual_monomial_mem _ (pickedMonomial b j).1 (pickedMonomial b j).2 hn).mp
  simpa using hm
noncomputable def actualMonomialEquiv (b : RRLabel) :
    Fin (rrColumnCount (rrN b)) ≃ admissibleMonomial (rrN b) := by
  classical
  let f := fun j : Fin (rrColumnCount (rrN b)) =>
    (⟨pickedMonomial b j,pickedMonomial_admissible b j⟩ : admissibleMonomial (rrN b))
  have hn := actual_rrN_bound b
  have hlen := actual_monomials_length (rrN b) hn
  apply Equiv.ofBijective f
  constructor
  · intro j k h
    have e := congrArg Subtype.val h
    change pickedMonomial b j=pickedMonomial b k at e
    have hj : j.val < (rrMonomials (rrN b)).length := by rw [hlen]; exact j.isLt
    have hk : k.val < (rrMonomials (rrN b)).length := by rw [hlen]; exact k.isLt
    unfold pickedMonomial at e
    change ((rrMonomials (rrN b))[j.val]?).getD (0,0)=((rrMonomials (rrN b))[k.val]?).getD (0,0) at e
    rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk] at e
    apply Fin.ext
    exact (actual_monomials_nodup _).getElem_inj_iff.mp e
  · intro p
    have hm : p.val ∈ rrMonomials (rrN b) := by
      simpa using (actual_monomial_mem _ p.val.1 p.val.2 hn).mpr p.property
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hm
    refine ⟨⟨j,by rwa [hlen] at hj⟩,?_⟩
    apply Subtype.ext
    change ((rrMonomials (rrN b))[j]?).getD (0,0)=p.val
    rw [List.getElem?_eq_getElem hj]
    exact he
#print axioms actual_monomial_mem
#print axioms actual_monomials_nodup
#print axioms actual_monomials_length
#print axioms actualMonomialEquiv
end RR1296D3ActualMonomialBasis