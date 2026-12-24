import D5AtlasInitialLowProjective
namespace D5AtlasInitialBoundaryDim
open D5AtlasInitialLowProjective D5AtlasInitialBadPolynomial D5AtlasInitialBadShape D5AtlasInitialBoundary
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawSeedGuardComplete D5AtlasRawGeneratorDim
open scoped Cardinal
set_option maxHeartbeats 1000000
variable {K:Type}[Field K][CharZero K]
def ParamLow (c r w:K):Prop:=∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤1∧c∈L∧r∈L∧w∈L
theorem czero_dim (r w:K)(h:D0 r w=0):ParamLow 0 r w:=by
  obtain ⟨L,hL,hC,hW⟩:=constants_plus (![w]:Fin 1→K)
  have hw:w∈L:=hW 0
  have H:r^2= -(1+4*w^3)/3:=by
    unfold D0 at h
    field_simp
    linear_combination h
  have hR:r^2∈L:=by
    rw [H]
    exact L.div_mem (L.neg_mem (L.add_mem L.one_mem (L.mul_mem (by simpa using L.algebraMap_mem (4:ℚ)) (pow_mem hw _)))) (by simpa using L.algebraMap_mem (3:ℚ))
  obtain ⟨E,hE,hLE,hr⟩:=pow_extend L r 2 (by decide) hR
  exact ⟨E,hE.le.trans hL,E.zero_mem,hr,hLE hw⟩
theorem rzero_K_dim (c w:K)(h:K0 c w=0):ParamLow c 0 w:=by
  obtain ⟨L,hL,hC,hA⟩:=constants_plus (![c]:Fin 1→K)
  have hc:c∈L:=hA 0
  have H:w^3=(c^6-1)/4:=by
    unfold K0 at h
    field_simp
    linear_combination -h
  have hW:w^3∈L:=by rw [H];exact L.div_mem (L.sub_mem (pow_mem hc _) L.one_mem) (by simpa using L.algebraMap_mem (4:ℚ))
  obtain ⟨E,hE,hLE,hw⟩:=pow_extend L w 3 (by decide) hW
  exact ⟨E,hE.le.trans hL,hLE hc,E.zero_mem,hw⟩
theorem rzero_d_dim (P:Fin 5→ℚ)(c w:K)
    (h03:algebraMap ℚ K (P 0)+algebraMap ℚ K (P 3)≠0)
    (h:polar (Araw c 0 w) (fun i=>algebraMap ℚ K (P i))=0):ParamLow c 0 w:=by
  by_cases hK:K0 c w=0
  · exact rzero_K_dim c w hK
  let T:Fin 5→K:=fun i=>algebraMap ℚ K (P i)
  have H:polar (row c) T=0:=by
    change polar (Araw c 0 w) T=0 at h
    rw [rzero,(polar_scale (row c) T _).1] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hK)
  rw [row_polar] at H
  have EQ:c^2= -(T 1+T 2)/(T 0+T 3):=by
    apply (eq_div_iff h03).2
    linear_combination H
  obtain ⟨L,hL,hC,hW⟩:=constants_plus (![w]:Fin 1→K)
  have hT (i:Fin 5):T i∈L:=L.algebraMap_mem _
  have hx:c^2∈L:=by rw [EQ];exact L.div_mem (L.neg_mem (L.add_mem (hT 1) (hT 2))) (L.add_mem (hT 0) (hT 3))
  obtain ⟨E,hE,hLE,hc⟩:=pow_extend L c 2 (by decide) hx
  exact ⟨E,hE.le.trans hL,hc,E.zero_mem,hLE (hW 0)⟩
theorem rzero_E_dim (P:Fin 5→ℚ)(c w:K)
    (h01:(algebraMap ℚ K (P 0))≠algebraMap ℚ K (P 1))
    (h02:(algebraMap ℚ K (P 0))≠algebraMap ℚ K (P 2))
    (hOpp:∀ i j:Fin 5,i≠j→algebraMap ℚ K (P i)+algebraMap ℚ K (P j)≠0)
    (H:let Q:=secant (Araw c 0 w) (fun i=>algebraMap ℚ K (P i));E1 Q∨E2 Q∨E3 Q):ParamLow c 0 w:=by
  by_cases hK:K0 c w=0
  · exact rzero_K_dim c w hK
  let T:Fin 5→K:=fun i=>algebraMap ℚ K (P i)
  change E1 (secant (Araw c 0 w) T)∨E2 (secant (Araw c 0 w) T)∨E3 (secant (Araw c 0 w) T) at H
  rw [rzero,secant_scale,bad_scale _ _ (pow_ne_zero _ hK)] at H
  have hc:=rowbad_algebraic P c h01 h02 hOpp H
  obtain ⟨L,hL,hC,hW⟩:=constants_plus (![w]:Fin 1→K)
  exact ⟨L,hL,hC c hc,L.zero_mem,hW 0⟩
#print axioms czero_dim
#print axioms rzero_K_dim
#print axioms rzero_d_dim
#print axioms rzero_E_dim
end D5AtlasInitialBoundaryDim



