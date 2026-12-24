import D5AtlasRawDirectionTrdeg
namespace D5AtlasInitialDirectionTrdeg
open AlgebraicIndependent D5AtlasRawDirectionTrdeg
open scoped Cardinal
variable {K:Type}[Field K][CharZero K]
/-- Generic three directions cannot enter a bad point admitting a
    coordinate subfield of transcendence degree at most one. -/
theorem no_low3_on_line (a:Fin 3→ℚ)(h:Fin 3→K)(hInd:AlgebraicIndependent ℚ h)
    (t:K)(ht:t≠0)(L:IntermediateField ℚ K)(hL:Algebra.trdeg ℚ L≤1)
    (hx:∀ i,algebraMap ℚ K (a i)+t*h i∈L):False:=by
  let E:=IntermediateField.adjoin L ({t}:Set K)
  have htE:t∈E:=IntermediateField.subset_adjoin _ _ (Set.mem_singleton t)
  have ha(i:Fin 3):algebraMap ℚ K (a i)∈E:=by
    exact E.algebraMap_mem ⟨algebraMap ℚ K (a i),L.algebraMap_mem _⟩
  have Hh(i:Fin 3):h i∈E:=by
    have hx':algebraMap ℚ K (a i)+t*h i∈E:=E.algebraMap_mem ⟨_,hx i⟩
    have y:t*h i∈E:=by
      convert E.sub_mem hx' (ha i) using 1
      ring
    have z:t⁻¹*(t*h i)∈E:=E.mul_mem (E.inv_mem htE) y
    simpa [←mul_assoc,ht] using z

  let hE:Fin 3→E :=fun i=>⟨h i,Hh i⟩
  have hIndE:AlgebraicIndependent ℚ hE:=by
    exact (AlgHom.algebraicIndependent_iff (IsScalarTower.toAlgHom ℚ E K) (FaithfulSMul.algebraMap_injective E K)).mp hInd
  have lower:3≤Algebra.trdeg ℚ E:=by
    simpa using hIndE.cardinalMk_le_trdeg
  have hAdd:=trdeg_add_eq ℚ L (A:=E)
  have upper:Algebra.trdeg ℚ E≤2:=by
    rw [←hAdd]
    exact (add_le_add hL (singleton_trdeg L t)).trans (by norm_num)
  have : (3:Cardinal)≤2:=lower.trans upper
  norm_num at this
#print axioms no_low3_on_line
end D5AtlasInitialDirectionTrdeg
