import D5AtlasRawAffineRatio
namespace D5AtlasRawAffineDim
open D5AtlasRawAffineRatio D5AtlasRawTorusDim D5AtlasRawBoundaryDim
open D5AtlasRawGeneratorDim D5AtlasRawDeltaTorus
variable {K:Type}[Field K][CharZero K]
/-- Both affine leading coefficients vanish. Weighted inverse
    values force the line ratio algebraic; exactly four free
    coordinate generators suffice, including beta=0. -/
theorem affine_dim (r k l Lw u v:Fin 3→K)(α β:K)
    (h10:r 1-r 0≠0)(h20:r 2-r 0≠0)
    (hrC:∀ i,IsAlgebraic ℚ (r i))(hkC:∀ i,IsAlgebraic ℚ (k i))
    (hlC:∀ i,IsAlgebraic ℚ (l i))(hLC:∀ i,IsAlgebraic ℚ (Lw i))
    (hk:∀ i,k i≠0)(hl:∀ i,l i≠0)(hLw:Lw 0≠0)
    (h:∀ i,u i≠0∧v i≠0)
    (hp:∀ i,P k u v i=α+β*r i)
    (hQ:Lw 0*Q l u v 0+Lw 1*Q l u v 1+Lw 2*Q l u v 2=0):
    ∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤4∧
      (∀ z:K,IsAlgebraic ℚ z→z∈L)∧(∀ i,u i∈L)∧∀ i,v i∈L:=by
  have hm:M u v≠0:=by
    unfold M
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (h 0).1 (h 1).1) (h 2).1) (h 0).2) (h 1).2) (h 2).2
  by_cases hβ:β=0
  · obtain ⟨L,hL,hC,hV⟩:=constants_plus ![α,M u v,v 1,v 2]
    have hα:α∈L:=hV 0
    have hmL:M u v∈L:=hV 1
    have hv1:v 1∈L:=hV 2
    have hv2:v 2∈L:=hV 3
    have Hwp(i:Fin 3):Wp u v i∈L:=by
      have Eq:Wp u v i=P k u v i/k i:=by unfold P;field_simp [hk i]
      rw [Eq,hp,hβ,zero_mul,add_zero]
      exact L.div_mem hα (hC _ (hkC i))
    obtain ⟨hU,hV'⟩:=field_inverse L u v h hmL Hwp hv1 hv2
    exact ⟨L,hL,hC,hU,hV'⟩
  · let z:=α/β
    have hz:β*z=α:=by dsimp [z];field_simp
    have H(i:Fin 3):β*(z+r i)*Q l u v i=(k i*l i)*M u v:=by
      have H1:P k u v i*Q l u v i=(k i*l i)*M u v:=by
        unfold P Q
        linear_combination (k i*l i)*paired_product u v i
      rw [hp] at H1
      linear_combination H1+(Q l u v i)*hz
    have E:=ratio_clear (M u v) β z (r 0) (r 1) (r 2) (k 0*l 0) (k 1*l 1) (k 2*l 2)
      (Q l u v 0) (Q l u v 1) (Q l u v 2) (Lw 0) (Lw 1) (Lw 2) hm (H 0) (H 1) (H 2) hQ
    obtain ⟨L,hL,hC,hV⟩:=constants_plus ![β,M u v,v 1,v 2]
    have hb:β∈L:=hV 0
    have hmL:M u v∈L:=hV 1
    have hv1:v 1∈L:=hV 2
    have hv2:v 2∈L:=hV 3
    let rr:Fin 3→L:=fun i=>⟨r i,hC _ (hrC i)⟩
    let cc:Fin 3→L:=fun i=>⟨Lw i*(k i*l i),L.mul_mem (hC _ (hLC i)) (L.mul_mem (hC _ (hkC i)) (hC _ (hlC i)))⟩
    have hcc:cc 0≠0:=fun H=>mul_ne_zero hLw (mul_ne_zero (hk 0) (hl 0)) (congrArg Subtype.val H)
    have h10':rr 1-rr 0≠0:=fun H=>h10 (congrArg Subtype.val H)
    have h20':rr 2-rr 0≠0:=fun H=>h20 (congrArg Subtype.val H)
    have hza:=ratio_algebraic L (rr 0) (rr 1) (rr 2) (cc 0) (cc 1) (cc 2) hcc h10' h20' z E
    obtain ⟨J,hJ,hLJ,hAJ⟩:=close_field L
    have hzJ:z∈J:=hAJ z hza
    have Hwp(i:Fin 3):Wp u v i∈J:=by
      have Eq:Wp u v i=P k u v i/k i:=by unfold P;field_simp [hk i]
      rw [Eq,hp,←hz]
      exact J.div_mem (J.add_mem (J.mul_mem (hLJ hb) hzJ) (J.mul_mem (hLJ hb) (hLJ (hC _ (hrC i))))) (hLJ (hC _ (hkC i)))
    obtain ⟨hU,hV'⟩:=field_inverse J u v h (hLJ hmL) Hwp (hLJ hv1) (hLJ hv2)
    exact ⟨J,hJ ▸ hL,fun x hx=>hLJ (hC x hx),hU,hV'⟩
#print axioms affine_dim
end D5AtlasRawAffineDim

