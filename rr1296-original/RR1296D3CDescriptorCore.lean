import Lean
namespace RR1296D3CDescriptorCore

def descriptors (s:Fin 9→Nat)(v:Fin 4→Nat) : List (Nat × Nat) :=
  ((List.finRange 9).flatMap fun g => (List.range (s g)).map fun k => (g.val,k)) ++
  ((List.finRange 4).flatMap fun g => (List.range (v g)).map fun k => (9+g.val,k))

def fixedPred (s:Fin 9→Nat)(g k:Nat):Prop :=
  ∃ j:Fin 9,g=j.val ∧ k<s j
def activePred (v:Fin 4→Nat)(g k:Nat):Prop :=
  ∃ j:Fin 4,g=9+j.val ∧ k<v j

theorem descriptor_mem_iff (s:Fin 9→Nat)(v:Fin 4→Nat)(g k:Nat):
  (g,k) ∈ descriptors s v ↔ fixedPred s g k ∨ activePred v g k := by
  unfold descriptors fixedPred activePred
  simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range,
    List.mem_finRange,true_and,Prod.mk.injEq]
  constructor
  · rintro (⟨j,l,hl,rfl,rfl⟩|⟨j,l,hl,rfl,rfl⟩)
    · exact Or.inl ⟨j,rfl,hl⟩
    · exact Or.inr ⟨j,rfl,hl⟩
  · rintro (⟨j,rfl,hl⟩|⟨j,rfl,hl⟩)
    · exact Or.inl ⟨j,k,hl,rfl,rfl⟩
    · exact Or.inr ⟨j,k,hl,rfl,rfl⟩

theorem descriptor_of_index (s:Fin 9→Nat)(v:Fin 4→Nat)
  (r:Fin (descriptors s v).length):
  (descriptors s v).getD r.val (0,0) ∈ descriptors s v := by
  change ((descriptors s v)[r.val]?).getD (0,0) ∈ descriptors s v
  rw [List.getElem?_eq_getElem r.isLt]
  exact List.getElem_mem r.isLt

theorem descriptor_exists_index (s:Fin 9→Nat)(v:Fin 4→Nat)
  (g k:Nat)(hm:(g,k) ∈ descriptors s v):
  ∃r:Fin (descriptors s v).length,(descriptors s v).getD r.val (0,0)=(g,k) := by
  rcases List.mem_iff_getElem.mp hm with ⟨q,hq,he⟩
  refine ⟨⟨q,hq⟩,?_⟩
  change ((descriptors s v)[q]?).getD (0,0)=(g,k)
  rw [List.getElem?_eq_getElem hq]
  exact he

theorem descriptor_member_bounds (s:Fin 9→Nat)(v:Fin 4→Nat)
  (hs:∀j,s j≤8)(hv:∀j,v j≤6)(g k:Nat)
  (hm:(g,k)∈descriptors s v):
  (g<9→k<8) ∧ (9≤g→k<6) := by
  rcases (descriptor_mem_iff s v g k).mp hm with ⟨j,rfl,hk⟩|⟨j,rfl,hk⟩
  · have H:=hs j
    omega
  · have H:=hv j
    omega

theorem descriptor_index_bounds (s:Fin 9→Nat)(v:Fin 4→Nat)
  (hs:∀j,s j≤8)(hv:∀j,v j≤6)(r:Fin (descriptors s v).length):
  let p:=(descriptors s v).getD r.val (0,0)
  (p.1<9→p.2<8) ∧ (9≤p.1→p.2<6) := by
  have hm:=descriptor_of_index s v r
  generalize he:(descriptors s v).getD r.val (0,0)=p at hm ⊢
  obtain ⟨g,k⟩:=p
  exact descriptor_member_bounds s v hs hv g k hm

theorem descriptor_default_or_index (s:Fin 9→Nat)(v:Fin 4→Nat)
  (r:Nat):
  (descriptors s v).getD r (0,0)=(0,0) ∨
  (descriptors s v).getD r (0,0)∈descriptors s v := by
  by_cases h:r<(descriptors s v).length
  · exact Or.inr (descriptor_of_index s v ⟨r,h⟩)
  · left
    change ((descriptors s v)[r]?).getD (0,0)=(0,0)
    rw [List.getElem?_eq_none (by omega)]
    rfl

theorem descriptor_any_index_bounds (s:Fin 9→Nat)(v:Fin 4→Nat)
  (hs:∀j,s j≤8)(hv:∀j,v j≤6)(r:Nat):
  let p:=(descriptors s v).getD r (0,0)
  (p.1<9→p.2<8) ∧ (9≤p.1→p.2<6) := by
  have H:=descriptor_default_or_index s v r
  generalize he:(descriptors s v).getD r (0,0)=p at H ⊢
  rcases H with h|h
  · rw [h]
    decide
  · obtain ⟨g,k⟩:=p
    exact descriptor_member_bounds s v hs hv g k h

#print axioms descriptor_mem_iff
#print axioms descriptor_of_index
#print axioms descriptor_exists_index
#print axioms descriptor_member_bounds
#print axioms descriptor_index_bounds
#print axioms descriptor_default_or_index
#print axioms descriptor_any_index_bounds

theorem descriptor_length (s:Fin 9→Nat)(v:Fin 4→Nat) :
  (descriptors s v).length =
   (s 0+s 1+s 2+s 3+s 4+s 5+s 6+s 7+s 8) + (v 0+v 1+v 2+v 3) := by
  simp [descriptors,List.finRange_succ,List.flatMap_map] <;> omega

#print axioms descriptor_length
end RR1296D3CDescriptorCore
