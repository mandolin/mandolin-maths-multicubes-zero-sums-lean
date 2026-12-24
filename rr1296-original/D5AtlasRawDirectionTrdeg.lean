import D5AtlasRawJointDeltaLine
import D5SeedTrdeg
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
namespace D5AtlasRawDirectionTrdeg
open AlgebraicIndependent
open scoped Cardinal
variable {K:Type}[Field K][CharZero K]
/-- A single element raises transcendence degree by at most one. -/
theorem singleton_trdeg (L:IntermediateField ℚ K)(t:K):
    Algebra.trdeg L (IntermediateField.adjoin L ({t}:Set K))≤1:=by
  let E:=IntermediateField.adjoin L ({t}:Set K)
  let y:E:=⟨t,IntermediateField.subset_adjoin _ _ (Set.mem_singleton t)⟩
  have H:IntermediateField.adjoin L ({y}:Set E)=⊤:=by
    apply le_antisymm le_top
    intro x _
    have M: x.val∈(IntermediateField.adjoin L ({y}:Set E)).map E.val:=by
      apply (show E≤(IntermediateField.adjoin L ({y}:Set E)).map E.val from ?_) x.property
      apply IntermediateField.adjoin_le_iff.mpr
      intro a ha
      have heq:a=t:=Set.mem_singleton_iff.mp ha
      subst a
      exact ⟨y,IntermediateField.subset_adjoin _ _ (Set.mem_singleton y),rfl⟩
    obtain ⟨z,hz,hzx⟩:=M
    have Eq:z=x:=Subtype.ext hzx
    exact Eq ▸ hz
  have hAlg:Algebra.IsAlgebraic (Algebra.adjoin L ({y}:Set E)) E:=by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    rw [H]
    infer_instance
  letI:=hAlg
  have ht:=Algebra.IsAlgebraic.trdeg_le_cardinalMk L ({y}:Set E)
  simpa using ht
/-- Generic six directions cannot enter a bad point admitting a
    coordinate subfield of transcendence degree at most four. -/
theorem no_low_dim_on_line (a:Fin 6→ℚ)(h:Fin 6→K)(hInd:AlgebraicIndependent ℚ h)
    (t:K)(ht:t≠0)(L:IntermediateField ℚ K)(hL:Algebra.trdeg ℚ L≤4)
    (hx:∀ i,algebraMap ℚ K (a i)+t*h i∈L):False:=by
  let E:=IntermediateField.adjoin L ({t}:Set K)
  have htE:t∈E:=IntermediateField.subset_adjoin _ _ (Set.mem_singleton t)
  have ha(i:Fin 6):algebraMap ℚ K (a i)∈E:=by
    exact E.algebraMap_mem ⟨algebraMap ℚ K (a i),L.algebraMap_mem _⟩
  have Hh(i:Fin 6):h i∈E:=by
    have hx':algebraMap ℚ K (a i)+t*h i∈E:=E.algebraMap_mem ⟨_,hx i⟩
    have y:t*h i∈E:=by
      convert E.sub_mem hx' (ha i) using 1
      ring
    have z:t⁻¹*(t*h i)∈E:=E.mul_mem (E.inv_mem htE) y
    simpa [←mul_assoc,ht] using z

  let hE:Fin 6→E :=fun i=>⟨h i,Hh i⟩
  have hIndE:AlgebraicIndependent ℚ hE:=by
    exact (AlgHom.algebraicIndependent_iff (IsScalarTower.toAlgHom ℚ E K) (FaithfulSMul.algebraMap_injective E K)).mp hInd
  have lower:6≤Algebra.trdeg ℚ E:=by
    simpa using hIndE.cardinalMk_le_trdeg
  have hAdd:=trdeg_add_eq ℚ L (A:=E)
  have upper:Algebra.trdeg ℚ E≤5:=by
    rw [←hAdd]
    exact (add_le_add hL (singleton_trdeg L t)).trans (by norm_num)
  have : (6:Cardinal)≤5:=lower.trans upper
  norm_num at this
#print axioms singleton_trdeg
#print axioms no_low_dim_on_line
end D5AtlasRawDirectionTrdeg







