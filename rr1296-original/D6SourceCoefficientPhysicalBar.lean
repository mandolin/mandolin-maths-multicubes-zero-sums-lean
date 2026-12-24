import D6SourceCoefficientPhysicalLattice
set_option linter.all false
namespace AtlasD6CoefficientActual
open MvPolynomial Matrix AtlasD6SourceMultiCRT AtlasD6PolyEmbed364 AtlasIntegralBasis AtlasSixBridge AtlasD6RingMap AtlasD6StartMap D6ActualJbase
noncomputable section
def adjVecP (a:Fin 6→LocalPI):Fin 6→LocalPI:=(newMat a).adjugate *ᵥ AtlasSix.one6
theorem eval_adjVecP (v:Fin 364→ℤ)(a:Fin 6→LocalPI):MvPolynomial.eval v∘adjVecP a= (newMat (MvPolynomial.eval v∘a)).adjugate *ᵥ AtlasSix.one6:=by
 unfold adjVecP
 have h:=funext (RingHom.map_mulVec (MvPolynomial.eval v) (newMat a).adjugate (AtlasSix.one6:Fin 6→LocalPI))
 change MvPolynomial.eval v∘((newMat a).adjugate *ᵥ AtlasSix.one6)=_ at h
 rw [h]
 change (MvPolynomial.eval v).mapMatrix (newMat a).adjugate *ᵥ (MvPolynomial.eval v∘AtlasSix.one6) = _
 rw [RingHom.map_adjugate,newMat_map]
 congr 1
 funext i
 fin_cases i <;> simp [AtlasSix.one6]
theorem barP_mem (x:WP364)(hx:x∈intOrderP):enc (AtlasSix.barOf (decode x))∈intOrderP:=by
 obtain ⟨a,rfl⟩:=hx
 refine ⟨adjVecP a,?_⟩
 apply work_grid_ext
 intro v
 rw [eval_intEncP,eval_adjVecP,work_enc,bar_map,←work_decode,eval_intEncP]
 unfold intEnc
 rw [decode_enc]
 congr 1
 exact (bar_integral (MvPolynomial.eval v∘a)).symm
#print axioms eval_adjVecP
#print axioms barP_mem
end
end AtlasD6CoefficientActual

