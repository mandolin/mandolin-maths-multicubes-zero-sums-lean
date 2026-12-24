import D5AtlasRawDirectionTrdeg
namespace D5AtlasRawGeneratorDim
open AlgebraicIndependent
open scoped Cardinal
set_option maxHeartbeats 400000
variable {K:Type}[Field K][CharZero K]
/-- General bound for a field obtained by adjoining finitely many
    actual coordinates. -/
theorem adjoining_trdeg {k:ℕ}(L:IntermediateField ℚ K)(v:Fin k→K):
    Algebra.trdeg L (IntermediateField.adjoin L (Set.range v))≤k:=by
  let E:=IntermediateField.adjoin L (Set.range v)
  let y:Fin k→E:=fun i=>⟨v i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  have H:IntermediateField.adjoin L (Set.range y)=⊤:=by
    apply le_antisymm le_top
    intro x _
    have M:x.val∈(IntermediateField.adjoin L (Set.range y)).map E.val:=by
      apply (show E≤(IntermediateField.adjoin L (Set.range y)).map E.val from ?_) x.property
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨y i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩,rfl⟩
    obtain ⟨z,hz,hzx⟩:=M
    have Eq:z=x:=Subtype.ext hzx
    exact Eq ▸ hz
  have hAlg:Algebra.IsAlgebraic (Algebra.adjoin L (Set.range y)) E:=by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    rw [H]
    infer_instance
  letI:=hAlg
  have ht:=Algebra.IsAlgebraic.trdeg_le_cardinalMk L (Set.range y)
  exact ht.trans (by simpa using (Cardinal.mk_range_le (f:=y)))
/-- The whole algebraic constant field and k actual values can
    simultaneously be held in a subfield with trdeg <= k. -/
theorem constants_plus {k:ℕ}(v:Fin k→K):
    ∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤k∧
      (∀ x:K,IsAlgebraic ℚ x→x∈L)∧∀ i,v i∈L:=by
  let C:=algebraicClosure ℚ K
  let E:=IntermediateField.adjoin C (Set.range v)
  let L:=E.restrictScalars ℚ
  letI : Algebra.IsAlgebraic ℚ C := ⟨fun x=>IntermediateField.isAlgebraic_iff.mpr ((mem_algebraicClosure_iff).mp x.property)⟩
  have HC:Algebra.trdeg ℚ C=0:=trdeg_eq_zero
  have HE:Algebra.trdeg C E≤k:=adjoining_trdeg C v
  have ADD:=trdeg_add_eq ℚ C (A:=E)
  have Hd:Algebra.trdeg ℚ E≤k:=by rw [←ADD,HC,zero_add];exact HE
  have hL:Algebra.trdeg ℚ L≤k:=by exact Hd
  refine ⟨L,hL,?_,?_⟩
  · intro x hx
    have H:x∈C:=(mem_algebraicClosure_iff).2 hx
    exact E.algebraMap_mem ⟨x,H⟩
  · intro i
    change v i∈E
    exact IntermediateField.subset_adjoin C (Set.range v) ⟨i,rfl⟩
/-- Any tuple with two distinct exact zero slots belongs to a
    four-generator field, including all algebraic constants. -/
theorem two_zero_tuple (v:Fin 6→K)(i j:Fin 6)(hij:i≠j)(hi:v i=0)(hj:v j=0):
    ∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤4∧
      (∀ x:K,IsAlgebraic ℚ x→x∈L)∧∀ k,v k∈L:=by
  classical
  let S:Finset (Fin 6):=Finset.univ.erase i |>.erase j
  have Hcard:S.card=4:=by
    simp [S,Finset.card_erase_of_mem,Finset.mem_erase,hij.symm]
  let e:Fin 4≃S:=(Fintype.equivFinOfCardEq (by simpa using Hcard)).symm
  obtain ⟨L,hL,hC,hV⟩:=constants_plus (fun t:Fin 4=>v (e t).val)
  refine ⟨L,hL,hC,?_⟩
  intro k
  by_cases hki:k=i
  · rw [hki,hi];exact L.zero_mem
  · by_cases hkj:k=j
    · rw [hkj,hj];exact L.zero_mem
    · have hmem:k∈S:=by simp [S,hki,hkj]
      let z:S:=⟨k,hmem⟩
      have E:e (e.symm z)=z:=e.apply_symm_apply _
      exact (show v k∈L by simpa only [E] using hV (e.symm z))
#print axioms adjoining_trdeg
#print axioms constants_plus
#print axioms two_zero_tuple
end D5AtlasRawGeneratorDim




