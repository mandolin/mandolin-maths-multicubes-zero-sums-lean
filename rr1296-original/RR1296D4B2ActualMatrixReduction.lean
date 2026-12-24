import RR1296D4B2ActualOrderReduction
namespace RR1296D4B2ActualMatrixReduction
open Module Polynomial Matrix RR1296D4B2ActualOrderReduction RR1296D4B2ActualModPTopAdjugate
variable {R : Type*} [CommRing R]
noncomputable def basis33 (f : R[X]) (hf : f.Monic) (hd : f.natDegree=33) : Basis (Fin 33) R (AdjoinRoot f) :=
  (AdjoinRoot.powerBasisAux' hf).reindex (finCongr hd)
theorem basis33_repr_coeff (f : R[X]) (hf : f.Monic) (hd : f.natDegree=33) (x : AdjoinRoot f) (i : Fin 33) :
    (basis33 f hf hd).repr x i=(AdjoinRoot.modByMonicHom hf x).coeff i.val := by
  rw [basis33,Basis.repr_reindex_apply,AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  rfl
theorem basis33_pow (f : R[X]) (hf : f.Monic) (hd : f.natDegree=33) (i : Fin 33) :
    basis33 f hf hd i=(AdjoinRoot.root f)^i.val := by
  rw [basis33,Basis.reindex_apply]
  exact (AdjoinRoot.powerBasis' hf).basis_eq_pow _
noncomputable def actualMulMatrix33 (f : R[X]) (hf : f.Monic) (hd : f.natDegree=33) (a : AdjoinRoot f) : Matrix (Fin 33) (Fin 33) R :=
  LinearMap.toMatrix (basis33 f hf hd) (basis33 f hf hd) (Algebra.lmul R (AdjoinRoot f) a)
noncomputable def actualOneVector33 (f : R[X]) (hf : f.Monic) (hd : f.natDegree=33) : Fin 33→R := (basis33 f hf hd).equivFun 1
theorem reducedPoly_monic (f : ℤ[X]) (p : ℕ) (hf : f.Monic) : (reducedPoly f p).Monic := hf.map _
theorem reducedPoly_degree (f : ℤ[X]) (p : ℕ) [Nontrivial (ZMod p)] (hf : f.Monic) (hd : f.natDegree=33) : (reducedPoly f p).natDegree=33 := by
  rw [reducedPoly,hf.natDegree_map,hd]
theorem reduceOrder_mk (f : ℤ[X]) (p : ℕ) (g : ℤ[X]) :
    reduceOrder f p (AdjoinRoot.mk f g)=AdjoinRoot.mk (reducedPoly f p) (g.map (Int.castRingHom (ZMod p))) := by
  unfold reduceOrder AdjoinRoot.map
  rw [AdjoinRoot.lift_mk,←Polynomial.eval₂_map,←AdjoinRoot.algebraMap_eq,←Polynomial.aeval_def,AdjoinRoot.aeval_eq]
theorem repr33_reduction (f : ℤ[X]) (p : ℕ) [Nontrivial (ZMod p)] (hf : f.Monic) (hd : f.natDegree=33)
    (x : AdjoinRoot f) (i : Fin 33) :
    (basis33 (reducedPoly f p) (reducedPoly_monic f p hf) (reducedPoly_degree f p hf hd)).repr (reduceOrder f p x) i =
      (((basis33 f hf hd).repr x i:ℤ):ZMod p) := by
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective (g:=f) x
  rw [basis33_repr_coeff,basis33_repr_coeff,reduceOrder_mk,AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk]
  change ((g.map (Int.castRingHom (ZMod p))) %ₘ (f.map (Int.castRingHom (ZMod p)))).coeff i.val=(((g%ₘ f).coeff i.val:ℤ):ZMod p)
  rw [←map_modByMonic (Int.castRingHom (ZMod p)) hf,coeff_map]
  rfl
theorem matrix33_reduction (f : ℤ[X]) (p : ℕ) [Nontrivial (ZMod p)] (hf : f.Monic) (hd : f.natDegree=33) (a : AdjoinRoot f) :
    (Int.castRingHom (ZMod p)).mapMatrix (actualMulMatrix33 f hf hd a)=
    actualMulMatrix33 (reducedPoly f p) (reducedPoly_monic f p hf) (reducedPoly_degree f p hf hd) (reduceOrder f p a) := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,actualMulMatrix33,LinearMap.toMatrix_apply]
  change (((basis33 f hf hd).repr (a*basis33 f hf hd j) i:ℤ):ZMod p)=
    (basis33 (reducedPoly f p) (reducedPoly_monic f p hf) (reducedPoly_degree f p hf hd)).repr (reduceOrder f p a*basis33 (reducedPoly f p) (reducedPoly_monic f p hf) (reducedPoly_degree f p hf hd) j) i
  rw [basis33_pow,basis33_pow,←reduceOrder_root f p,←map_pow,←map_mul,repr33_reduction]
theorem oneVector33_reduction (f : ℤ[X]) (p : ℕ) [Nontrivial (ZMod p)] (hf : f.Monic) (hd : f.natDegree=33) (i : Fin 33) :
    ((actualOneVector33 f hf hd i:ℤ):ZMod p)=actualOneVector33 (reducedPoly f p) (reducedPoly_monic f p hf) (reducedPoly_degree f p hf hd) i := by
  unfold actualOneVector33
  rw [Basis.equivFun_apply,Basis.equivFun_apply,←map_one (reduceOrder f p),repr33_reduction]
#print axioms basis33_repr_coeff
#print axioms matrix33_reduction
#print axioms oneVector33_reduction
end RR1296D4B2ActualMatrixReduction

