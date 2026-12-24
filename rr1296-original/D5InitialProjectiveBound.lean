import D5InitialAffineBound
import Mathlib.FieldTheory.RatFunc.Luroth
namespace D5InitialProjectiveBound
open AlgebraicIndependent
open scoped Cardinal
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
variable {K:Type}[Field K][CharZero K]
abbrev F (K:Type)[Field K]:=RatFunc K
noncomputable def scaled (y:Fin 4→K):Fin 4→F K:=fun i=>(RatFunc.X:F K)*algebraMap K (F K) (y i)
/-- Restoring one independent common scale to a normalized projective
tuple raises the generated field's trdeg by at least one. This is an
explicit rational-function extension, not a dimension citation. -/
theorem scale_trdeg (y:Fin 4→K)(j:Fin 4)(hj:y j=1):
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range y))+1≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range (scaled y))):=by
  let L:=IntermediateField.adjoin ℚ (Set.range y)
  let φ:K→ₐ[ℚ]F K:=IsScalarTower.toAlgHom ℚ K (F K)
  let M:=L.map φ
  let B:=φ.fieldRange
  let E:=IntermediateField.adjoin ℚ (Set.range (scaled y))
  let s: F K:=RatFunc.X
  have hs:s≠0:=RatFunc.X_ne_zero
  have hsE:s∈E:=by
    have H:scaled y j∈E:=IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩
    simpa [scaled,hj,s] using H
  have hy(i:Fin 4):φ (y i)∈E:=by
    have H:scaled y i∈E:=IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩
    have J:s⁻¹*scaled y i∈E:=E.mul_mem (E.inv_mem hsE) H
    change s⁻¹*(s*φ (y i))∈E at J
    simpa [←mul_assoc,hs] using J
  have hME:M≤E:=by
    apply IntermediateField.map_le_iff_le_comap.mpr
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact hy i
  have hMB:M≤B:=by
    intro x hx
    obtain ⟨a,ha,rfl⟩:=hx
    exact ⟨a,rfl⟩
  let eB:=φ.equivFieldRange
  have hsB:Transcendental B s:=by
    have H:=RatFunc.transcendental_X (K:=K)
    exact H.ringHom_of_comp_eq eB.toRingEquiv.toRingHom (RingHom.id (F K)) eB.surjective Function.injective_id (by ext a; rfl)
  have hsM:Transcendental M s:=
    Transcendental.of_tower_top_of_subalgebra_le (show M.toSubalgebra≤B.toSubalgebra from hMB) hsB
  let EL:=IntermediateField.extendScalars hME
  let q:EL:=⟨s,hsE⟩
  have hq:Transcendental M q:=by
    apply (transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective EL (F K))).mp
    exact hsM
  letI:Algebra.Transcendental M EL:=⟨q,hq⟩
  have htr:1≤Algebra.trdeg M EL:=by
    have H:=Cardinal.add_one_le_of_lt (trdeg_pos M EL)
    simpa using H
  have Hadd:=trdeg_add_eq ℚ M (A:=EL)
  have hML:Algebra.trdeg ℚ L=Algebra.trdeg ℚ M:=(L.equivMap φ).trdeg_eq
  calc
    Algebra.trdeg ℚ L+1=Algebra.trdeg ℚ M+1:=by rw [hML]
    _≤Algebra.trdeg ℚ M+Algebra.trdeg M EL:=add_le_add le_rfl htr
    _=Algebra.trdeg ℚ EL:=Hadd
    _=Algebra.trdeg ℚ E:=rfl
/-- Given actual homogeneous-scaled common zero, no projective
transcendence degree greater than one is possible. -/
theorem projective_bound (y:Fin 4→K)(j:Fin 4)(hj:y j=1)
    (f g:MvPolynomial (Fin 4) ℚ)(hf:Irreducible f)(hfg:¬f∣g)
    (hF:MvPolynomial.aeval (scaled y) f=0)(hG:MvPolynomial.aeval (scaled y) g=0):
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range y))≤1:=by
  have H:Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range y))+1≤2:=
    (scale_trdeg y j hj).trans (D5InitialAffineBound.affine_bound (scaled y) f g hf hfg hF hG)
  by_contra! H'
  have H2:2≤Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range y)):=by
    calc
      2=((1+1:ℕ):Cardinal):=rfl
      _=1+1:=Nat.cast_add 1 1
      _≤_:=Cardinal.add_one_le_of_lt H'
  have E:(2:Cardinal)+1≤2:=(add_le_add H2 (le_refl 1)).trans H
  have E3:(3:Cardinal)≤2:=by
    calc
      3=((2+1:ℕ):Cardinal):=rfl
      _=2+1:=Nat.cast_add 2 1
      _≤2:=E
  norm_num at E3
#print axioms scale_trdeg
#print axioms projective_bound
end D5InitialProjectiveBound

