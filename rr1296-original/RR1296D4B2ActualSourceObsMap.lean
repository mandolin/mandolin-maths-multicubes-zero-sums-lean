import RR1296D4B2ActualThetaMap
namespace RR1296D4B2ActualSourceObsMap
open Polynomial Matrix Module RR1296D4B2ActualMatrixReduction RR1296D4B2ActualTopRowExact RR1296D4B2ActualThetaMap GammaActualQuotientMul GammaUpperProductionCore
variable {K:Type*}[CommRing K][Nontrivial K]
lemma matrix33_reindexed (f:K[X])(hf:f.Monic)(hd:f.natDegree=33)(a:AdjoinRoot f):
 actualMulMatrix33 f hf hd a=Matrix.reindex (finCongr hd) (finCongr hd) (matQ f hf a) := by
 ext i j
 simp only [actualMulMatrix33,LinearMap.toMatrix_apply,basis33,Basis.repr_reindex_apply,Basis.reindex_apply,Matrix.reindex_apply,Matrix.submatrix_apply]
 change _=LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.powerBasisAux' hf) (lm f a) ((finCongr hd).symm i) ((finCongr hd).symm j)
 rw [LinearMap.toMatrix_apply];rfl
noncomputable def topPhi (f:K[X])(hd:f.natDegree=33):Fin f.natDegree→K:=Pi.single (⟨32,by omega⟩:Fin f.natDegree) 1
lemma generic_top_obs (f:K[X])(hf:f.Monic)(hd:f.natDegree=33)(a x:AdjoinRoot f):
 ((actualMulMatrix33 f hf hd a).adjugate*ᵥ(basis33 f hf hd).equivFun x) 32=obs f hf a (topPhi f hd) x:=by
 let e:=finCongr hd
 let j:Fin f.natDegree:=⟨32,by omega⟩
 let b:=AdjoinRoot.powerBasisAux' hf
 let M:=matQ f hf a
 have Ej:e.symm 32=j:=rfl
 have Ev:(basis33 f hf hd).equivFun x=fun i=>b.repr x (e.symm i):=by funext i;rw [Basis.equivFun_apply,basis33,Basis.repr_reindex_apply]
 rw [matrix33_reindexed,Matrix.adjugate_reindex,Ev]
 unfold obs alphaMatrix topPhi
 rw [←dotProduct_mulVec]
 change ((reindex e e M.adjugate)*ᵥ(fun i=>b.repr x (e.symm i))) 32=(Pi.single j 1) ⬝ᵥ(M.adjugate*ᵥ b.repr x)
 simp only [mulVec,dotProduct,Matrix.reindex_apply,Matrix.submatrix_apply,Ej]
 rw [Finset.sum_eq_single j]
 · simp only [Pi.single_eq_same,one_mul];exact e.symm.sum_comp (fun i=>M.adjugate j i*b.repr x i)
 · intro i _ hij;simp [Pi.single_eq_of_ne hij]
 · simp
lemma actual_obs_map (φ:ℤ→+*K)(f:ℤ[X])(hf:f.Monic)(hd:f.natDegree=33)(a g:ℤ[X]):
 φ (actualThetaInt f hf hd (AdjoinRoot.mk f a) (AdjoinRoot.mk f g))=obs (f.map φ) (hf.map φ) (AdjoinRoot.mk (f.map φ) (a.map φ)) (topPhi (f.map φ) (by rw [hf.natDegree_map,hd])) (AdjoinRoot.mk (f.map φ) (g.map φ)):=by
 rw [actualThetaMap_mk φ f hf hd a g,generic_top_obs]
#print axioms actual_obs_map
end RR1296D4B2ActualSourceObsMap
