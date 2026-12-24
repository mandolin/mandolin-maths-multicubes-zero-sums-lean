import RR1296PortableCoreBridge
namespace RR1296PortableProjectionCore
open RR1296Portable RR1296PortableCoreBridge

theorem weight_bound (k:Nat) : weight k≤40 := by
  have h0:flag k 0<2:=Nat.mod_lt _ (by decide)
  have h1:flag k 1<2:=Nat.mod_lt _ (by decide)
  have h2:flag k 2<2:=Nat.mod_lt _ (by decide)
  have h3:flag k 3<2:=Nat.mod_lt _ (by decide)
  have t0:trit k 0<3:=Nat.mod_lt _ (by decide)
  have t1:trit k 1<3:=Nat.mod_lt _ (by decide)
  have t2:trit k 2<3:=Nat.mod_lt _ (by decide)
  have t3:trit k 3<3:=Nat.mod_lt _ (by decide)
  unfold weight
  omega

theorem tagN_bounds (k:Nat) : 9≤tagN k ∧ tagN k≤23 := by
  have H:=weight_bound k
  unfold tagN tagH
  omega

theorem monomial_mem (N a b:Nat)(hN:4≤N) :
    (a,b)∈monomials N ↔ b<3 ∧ a+2*b≤N := by
  unfold monomials
  simp only [List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨b',hb',a',ha',rfl,rfl⟩
    omega
  · rintro ⟨hb,ha⟩
    exact ⟨b,hb,a,by omega,rfl,rfl⟩

def picked (k:Nat)(c:Fin (rankWidth k)) : Nat×Nat :=
  (monomials (tagN k))[c.val]?.getD (0,0)

theorem picked_admissible (k:Nat)(c:Fin (rankWidth k)) :
    (picked k c).2<3 ∧ (picked k c).1+2*(picked k c).2≤tagN k := by
  have hc : c.val<(monomials (tagN k)).length := by
    rw [portable_monomial_count]
    exact c.isLt
  have H : picked k c ∈ monomials (tagN k) := by
    unfold picked
    rw [List.getElem?_eq_getElem hc]
    exact List.getElem_mem hc
  have hN:=tagN_bounds k
  exact (monomial_mem (tagN k) _ _ (by omega)).mp H

theorem adjusted_admissible (k g:Nat)(c:Fin (rankWidth k)) :
    (adjustedMonomial k g c.val).2<3 ∧
    (adjustedMonomial k g c.val).1+2*(adjustedMonomial k g c.val).2≤23 := by
  have H:=picked_admissible k c
  have N:=tagN_bounds k
  change (picked k c).2<3 ∧
    (if g=1 then (picked k c).1+23-tagN k else (picked k c).1)+2*(picked k c).2≤23
  by_cases hg:g=1 <;> simp [hg] <;> omega

theorem adjusted_mem (k g:Nat)(c:Fin (rankWidth k)) :
    adjustedMonomial k g c.val ∈ monomials 23 := by
  have H:=adjusted_admissible k g c
  exact (monomial_mem 23 _ _ (by decide)).mpr H

theorem masterIndex_bound (k g:Nat)(c:Fin (rankWidth k)) : masterIndex k g c.val<66 := by
  have h:=List.idxOf_lt_length_of_mem (adjusted_mem k g c)
  rw [monomials_count 23 (by decide)] at h
  exact h

theorem masterIndex_reads (k g:Nat)(c:Fin (rankWidth k)) :
    (monomials 23)[masterIndex k g c.val]?.getD (0,0)=adjustedMonomial k g c.val := by
  have h : masterIndex k g c.val<(monomials 23).length := by
    rw [monomials_count 23 (by decide)]
    exact masterIndex_bound k g c
  unfold masterIndex at h ⊢
  rw [List.getElem?_eq_getElem h]
  exact List.getElem_idxOf h

theorem mother_canonical (g h j:Nat) : residue (motherPack g h j)=motherPack g h j := by
  unfold motherPack
  exact canonical_idem _

theorem matrix_canonical (k r c:Nat) : residue (matrixPack k r c)=matrixPack k r c := by
  unfold matrixPack
  exact mother_canonical _ _ _

#print axioms weight_bound
#print axioms tagN_bounds
#print axioms monomial_mem
#print axioms picked_admissible
#print axioms adjusted_admissible
#print axioms masterIndex_bound
#print axioms masterIndex_reads
#print axioms mother_canonical
#print axioms matrix_canonical
-- Only 9+42 shape checks on the existing mother arrays; no coefficient checks.
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) :=
  finForallDecidable n p d

theorem group_rows : ∀ g:Fin 9,(RR1296PortableMother.groupData g.val).size=groupPeriod g.val := by
  decide +kernel

theorem group_cols : ∀ (g:Fin 9)(h:Fin (groupPeriod g.val)),
    (((RR1296PortableMother.groupData g.val)[h.val]?).getD #[]).size=66 := by
  decide +kernel

#print axioms group_rows
#print axioms group_cols
end RR1296PortableProjectionCore