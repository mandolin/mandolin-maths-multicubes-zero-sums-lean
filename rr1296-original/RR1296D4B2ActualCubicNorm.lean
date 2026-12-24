import RR1296D4B2ActualQuadNormAdj
import D6CleanQBase
namespace RR1296D4B2ActualCubicNorm
open D6ActualJbase AtlasD6CubicFirst Polynomial Matrix AdjoinRoot Module
lemma cub_natDegree : (cubicMod (K:=ℚ)).natDegree=3 := natDegree_eq_of_degree_eq_some cubicMod_degree
noncomputable def cbasis : Basis (Fin 3) ℚ Cb0 := (AdjoinRoot.powerBasisAux' cubicMod_monic).reindex (finCongr cub_natDegree)
lemma cbasis_pow (i:Fin 3):cbasis i=(root (cubicMod (K:=ℚ)))^i.val := by
  rw [cbasis,Basis.reindex_apply]
  exact (AdjoinRoot.powerBasis' cubicMod_monic).basis_eq_pow _
def cubVec (x:Cub ℚ):Fin 3→ℚ:=![x.c0,x.c1,x.c2]
def cubUnit (j:Fin 3):Cub ℚ:=⟨if j=0 then 1 else 0,if j=1 then 1 else 0,if j=2 then 1 else 0⟩
lemma cbasis_decode (x:Cb0)(i:Fin 3):cbasis.repr x i=cubVec (cubDecode x) i := by
  rw [cbasis,Basis.repr_reindex_apply,AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  fin_cases i <;> rfl
lemma cbasis_encode (i:Fin 3):cbasis i=cubEncode (cubUnit i) := by
  rw [cbasis_pow,cubEncode_formula]
  fin_cases i <;> simp [cubUnit]
lemma cbasis_mul_matrix (x:Cb0) : LinearMap.toMatrix cbasis cbasis (Algebra.lmul ℚ Cb0 x)=
    !![(cubDecode x).c0,2*(cubDecode x).c2,2*(cubDecode x).c1;
       (cubDecode x).c1,(cubDecode x).c0,2*(cubDecode x).c2;
       (cubDecode x).c2,(cubDecode x).c1,(cubDecode x).c0] := by
  ext i j
  rw [LinearMap.toMatrix_apply,cbasis_encode,cbasis_decode]
  change cubVec (cubDecode (x*cubEncode (cubUnit j))) i=_
  conv_lhs => rw [←cubEncode_decode x,←cubEncode_mul,cubDecode_encode]
  fin_cases i <;> fin_cases j <;> simp [cubVec,cubUnit,cmul]
theorem actual_cubic_norm (x:Cb0):Algebra.norm ℚ x=cnorm (cubDecode x) := by
  letI := cubicMod_monic.free_adjoinRoot (R:=ℚ)
  letI := cubicMod_monic.finite_adjoinRoot (R:=ℚ)
  rw [Algebra.norm_apply,←LinearMap.det_toMatrix cbasis,cbasis_mul_matrix,Matrix.det_fin_three]
  unfold cnorm; simp; ring
#print axioms cbasis_mul_matrix
#print axioms actual_cubic_norm
end RR1296D4B2ActualCubicNorm

