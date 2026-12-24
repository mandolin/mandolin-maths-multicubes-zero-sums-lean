import D5AtlasRawPairDirection
namespace D5AtlasRawTorusDim
open AlgebraicIndependent D5AtlasRawGeneratorDim D5AtlasRawDeltaTorus D5AtlasRawBoundaryDim
open Polynomial
variable {K:Type}[Field K][CharZero K]
/-- A relative algebraic closure over a fixed low-dimensional
    coordinate subfield preserves its transcendence degree. -/
theorem close_field (L:IntermediateField ℚ K):
    ∃ E:IntermediateField ℚ K,Algebra.trdeg ℚ E=Algebra.trdeg ℚ L∧L≤E∧
      ∀ z:K,IsAlgebraic L z→z∈E:=by
  let A:=algebraicClosure L K
  let E:=A.restrictScalars ℚ
  letI:Algebra.IsAlgebraic L A:=⟨fun x=>IntermediateField.isAlgebraic_iff.mpr ((mem_algebraicClosure_iff).mp x.property)⟩
  have H:=trdeg_add_eq ℚ L (A:=A)
  have H0:Algebra.trdeg L A=0:=trdeg_eq_zero
  rw [H0,add_zero] at H
  refine ⟨E,H.symm,?_,?_⟩
  · intro z hz
    change z∈A
    exact A.algebraMap_mem ⟨z,hz⟩
  · intro z hz
    change z∈A
    exact mem_algebraicClosure_iff.mpr hz
theorem field_inverse (L:IntermediateField ℚ K)(u v:Fin 3→K)
    (h:∀ i,u i≠0∧v i≠0)(hm:M u v∈L)(hp:∀ i,Wp u v i∈L)
    (hv1:v 1∈L)(hv2:v 2∈L):
    (∀ i,u i∈L)∧∀ i,v i∈L:=by
  obtain ⟨hv0,hu0,hu1,hu2⟩:=fibre_inverse u v h
  have V0:v 0∈L:=by rw [hv0];exact L.div_mem (L.mul_mem (L.mul_mem (hp 0) (hp 1)) (hp 2)) (L.mul_mem (L.mul_mem hm hv1) hv2)
  refine ⟨?_,?_⟩
  · intro i
    fin_cases i
    · change u 0∈L;rw [hu0];exact L.div_mem (hp 0) (L.mul_mem hv1 hv2)
    · change u 1∈L;rw [hu1];exact L.div_mem (hp 1) (L.mul_mem V0 hv2)
    · change u 2∈L;rw [hu2];exact L.div_mem (hp 2) (L.mul_mem V0 hv1)
  · intro i
    fin_cases i <;> assumption
theorem quadratic_alg (L:IntermediateField ℚ K)(b c:L)(z:K)
    (h:z^2-(b:K)*z+(c:K)=0):IsAlgebraic L z:=by
  refine ⟨X^2-C b*X+C c,?_,?_⟩
  · intro E
    have H:=congrArg (fun f:L[X]=>coeff f 2) E
    simp [coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_C,coeff_X] at H
  · simpa using h
/-- The nonzero torus case of constant real part (a=e=0):
    each physical P_i satisfies a fixed quadratic, so the same
    four-generator field and its algebraic closure hold all inputs. -/
theorem constant_real_dim (k l u v:Fin 3→K)(f:K)
    (hkC:∀ i,IsAlgebraic ℚ (k i))(hlC:∀ i,IsAlgebraic ℚ (l i))
    (hk:∀ i,k i≠0)(h:∀ i,u i≠0∧v i≠0)
    (he:∀ i,P k u v i+Q l u v i=2*f):
    ∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤4∧
      (∀ z:K,IsAlgebraic ℚ z→z∈L)∧(∀ i,u i∈L)∧∀ i,v i∈L:=by
  obtain ⟨L,hL,hC,hV⟩:=constants_plus ![f,M u v,v 1,v 2]
  have hf:f∈L:=hV 0
  have hm:M u v∈L:=hV 1
  have hv1:v 1∈L:=hV 2
  have hv2:v 2∈L:=hV 3
  obtain ⟨E,hE,hLE,hAE⟩:=close_field L
  have HP(i:Fin 3):P k u v i∈E:=by
    let b:L:=⟨2*f,L.mul_mem (by simpa only [one_add_one_eq_two] using L.add_mem L.one_mem L.one_mem) hf⟩
    let c:L:=⟨k i*l i*M u v,L.mul_mem (L.mul_mem (hC _ (hkC i)) (hC _ (hlC i))) hm⟩
    apply hAE
    apply quadratic_alg L b c
    change (P k u v i)^2-2*f*P k u v i+k i*l i*M u v=0
    have H: P k u v i*Q l u v i=k i*l i*M u v:=by
      unfold P Q
      linear_combination (k i*l i)*paired_product u v i
    linear_combination (P k u v i)*he i-H
  have Hwp(i:Fin 3):Wp u v i∈E:=by
    have Eq:Wp u v i=P k u v i/k i:=by unfold P;field_simp [hk i]
    rw [Eq]
    exact E.div_mem (HP i) (hLE (hC _ (hkC i)))
  obtain ⟨hU,hV'⟩:=field_inverse E u v h (hLE hm) Hwp (hLE hv1) (hLE hv2)
  exact ⟨E,hE ▸ hL,fun z hz=>hLE (hC z hz),hU,hV'⟩
#print axioms close_field
#print axioms field_inverse
#print axioms quadratic_alg
#print axioms constant_real_dim
end D5AtlasRawTorusDim




