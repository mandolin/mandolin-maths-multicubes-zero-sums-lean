import RR1296D4B2ActualSlotMap
namespace RR1296D4B2ActualThetaMap
open Polynomial Matrix Module RR1296D4B2ActualMatrixReduction RR1296D4B2ActualTopRowExact RR1296D4B2ActualSourceUpperReverse GammaActualQuotientMul GammaUpperProductionCore
variable {K:Type*}[CommRing K][Nontrivial K]
lemma matrix33_mk_coeff (f:K[X])(hf:f.Monic)(hd:f.natDegree=33)(a:K[X])(i j:Fin 33):
 actualMulMatrix33 f hf hd (AdjoinRoot.mk f a) i j=((a*X^j.val)%ₘ f).coeff i.val := by
 rw [actualMulMatrix33,LinearMap.toMatrix_apply]
 change (basis33 f hf hd).repr (AdjoinRoot.mk f a*basis33 f hf hd j) i=_
 rw [basis33_pow,←AdjoinRoot.mk_X,←map_pow,←map_mul,basis33_repr_coeff,AdjoinRoot.modByMonicHom_mk]
lemma matrix33_map_mk (φ:ℤ→+*K)(f:ℤ[X])(hf:f.Monic)(hd:f.natDegree=33)(a:ℤ[X]):
 φ.mapMatrix (actualMulMatrix33 f hf hd (AdjoinRoot.mk f a))=actualMulMatrix33 (f.map φ) (hf.map φ) (by rw [hf.natDegree_map,hd]) (AdjoinRoot.mk (f.map φ) (a.map φ)) := by
 ext i j
 rw [RingHom.mapMatrix_apply,Matrix.map_apply,matrix33_mk_coeff,matrix33_mk_coeff,←coeff_map,map_modByMonic φ hf,Polynomial.map_mul,Polynomial.map_pow,map_X]
lemma repr33_map_mk (φ:ℤ→+*K)(f:ℤ[X])(hf:f.Monic)(hd:f.natDegree=33)(g:ℤ[X])(i:Fin 33):
 φ ((basis33 f hf hd).equivFun (AdjoinRoot.mk f g) i)=(basis33 (f.map φ) (hf.map φ) (by rw [hf.natDegree_map,hd])).equivFun (AdjoinRoot.mk (f.map φ) (g.map φ)) i := by
 simp only [Basis.equivFun_apply,basis33_repr_coeff,AdjoinRoot.modByMonicHom_mk]
 rw [←coeff_map,map_modByMonic φ hf]
lemma actualThetaMap_mk (φ:ℤ→+*K)(f:ℤ[X])(hf:f.Monic)(hd:f.natDegree=33)(a g:ℤ[X]):
 φ (actualThetaInt f hf hd (AdjoinRoot.mk f a) (AdjoinRoot.mk f g))=
 ((actualMulMatrix33 (f.map φ) (hf.map φ) (by rw [hf.natDegree_map,hd]) (AdjoinRoot.mk (f.map φ) (a.map φ))).adjugate *ᵥ
 (basis33 (f.map φ) (hf.map φ) (by rw [hf.natDegree_map,hd])).equivFun (AdjoinRoot.mk (f.map φ) (g.map φ))) 32 := by
 change φ (((actualMulMatrix33 f hf hd (AdjoinRoot.mk f a)).adjugate*ᵥ(basis33 f hf hd).equivFun (AdjoinRoot.mk f g)) 32)=_
 rw [←matrix33_map_mk φ f hf hd a,←RingHom.map_adjugate]
 simp only [mulVec,dotProduct,map_sum,map_mul,RingHom.mapMatrix_apply,Matrix.map_apply,repr33_map_mk]
#print axioms actualThetaMap_mk
end RR1296D4B2ActualThetaMap
