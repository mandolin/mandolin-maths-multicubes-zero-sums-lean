import D5AtlasInitialLowProjective
namespace D5AtlasInitialPullback
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawSeedInvolution D5AtlasRawSeedGuardComplete
open D5AtlasInitialLowProjective D5AtlasInitialBadShape
open scoped Cardinal
set_option maxHeartbeats 1000000
variable {K:Type}[Field K][CharZero K]
theorem polar_mem (L:IntermediateField ℚ K)(A P:Fin 5→K)(hA:∀ i,A i∈L)(hP:∀ i,P i∈L):polar A P∈L:=by
  unfold polar
  exact L.add_mem (L.add_mem (L.add_mem (L.add_mem (L.mul_mem (pow_mem (hA 0) _) (hP 0)) (L.mul_mem (pow_mem (hA 1) _) (hP 1))) (L.mul_mem (pow_mem (hA 2) _) (hP 2))) (L.mul_mem (pow_mem (hA 3) _) (hP 3))) (L.mul_mem (pow_mem (hA 4) _) (hP 4))
theorem secant_mem (L:IntermediateField ℚ K)(A P:Fin 5→K)(hA:∀ i,A i∈L)(hP:∀ i,P i∈L):
    ∀ i,secant A P i∈L:=by
  intro i
  exact L.sub_mem (L.mul_mem (polar_mem L A P hA hP) (hP i)) (L.mul_mem (polar_mem L P A hP hA) (hA i))
theorem Sraw_scale_inverse (c r w s:K)(B:Fin 5→K)(H:∀ i,Araw c r w i=s*B i):
    Sraw c r w=fun i=>s*tau B i:=by
  funext i
  fin_cases i
  · exact H 2
  · exact H 0
  · exact H 1
  · exact H 3
  · exact H 4
/-- Actual normalized seed inverse: if a projective Araw point is
represented over L, its c,r,w coordinates lie in a finite algebraic
extension and the transcendence degree does not grow. -/
theorem seed_low (L:IntermediateField ℚ K)(c r w s:K)(hc:c≠0)(hr:r≠0)(hs:s≠0)
    (B:Fin 5→K)(hB:∀ i,B i∈L)(H:∀ i,Araw c r w i=s*B i):
    ∃ E:IntermediateField ℚ K,Algebra.trdeg ℚ E=Algebra.trdeg ℚ L∧c∈E∧r∈E∧w∈E:=by
  let T:=tau B
  let S:=Sraw c r w
  have HS:S=fun i=>s*T i:=Sraw_scale_inverse c r w s B H
  have hT:∀ i,T i∈L:=by intro i;fin_cases i <;> apply hB
  have UT:U T∈L:=L.add_mem (hT 0) (hT 2)
  have VT:V T∈L:=L.add_mem (hT 1) (hT 3)
  have XT:X T∈L:=L.sub_mem (hT 0) (hT 2)
  have YT:Y T∈L:=L.sub_mem (hT 1) (hT 3)
  have ZT:Z T∈L:=hT 4
  have VS:V S=12*c*r:=by simp [S,V,Sraw];ring
  have US:U S= -(c^2)*V S:=by simp [S,U,V,Sraw];ring
  have RS:Y S+c*X S=r*V S:=by simp [S,U,V,X,Y,Sraw];ring
  have WS:Z S=w*V S:=by simp [S,Z,V,Sraw];ring
  have EU:U S=s*U T:=by rw [HS];simp [U];ring
  have EV:V S=s*V T:=by rw [HS];simp [V];ring
  have EX:X S=s*X T:=by rw [HS];simp [X];ring
  have EY:Y S=s*Y T:=by rw [HS];simp [Y];ring
  have EZ:Z S=s*Z T:=by rw [HS];rfl
  have hV:V T≠0:=by
    intro E
    rw [EV,E,mul_zero] at VS
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc) hr VS.symm
  have UC:U T= -(c^2)*V T:=by
    apply mul_left_cancel₀ hs
    rw [EU,EV] at US
    linear_combination US
  have RC:Y T+c*X T=r*V T:=by
    apply mul_left_cancel₀ hs
    rw [EX,EY,EV] at RS
    linear_combination RS
  have WC:Z T=w*V T:=by
    apply mul_left_cancel₀ hs
    rw [EZ,EV] at WS
    linear_combination WS
  have cEq:c^2= -(U T/V T):=by
    rw [UC,neg_mul,neg_div,neg_neg,mul_div_cancel_right₀ _ hV]
  have cMem:c^2∈L:=by rw [cEq];exact L.neg_mem (L.div_mem UT VT)
  obtain ⟨E,hE,hLE,hcE⟩:=pow_extend L c 2 (by decide) cMem
  have rEq:r=(Y T+c*X T)/V T:=(eq_div_iff hV).2 RC.symm
  have wEq:w=Z T/V T:=(eq_div_iff hV).2 WC.symm
  exact ⟨E,hE,hcE,by rw [rEq];exact E.div_mem (E.add_mem (hLE YT) (E.mul_mem hcE (hLE XT))) (hLE VT),by rw [wEq];exact E.div_mem (hLE ZT) (hLE VT)⟩

/-- On the actual c*r*q0≠0 chart, every forbidden E_i pullback lies in
a subfield of transcendence degree at most one over Q. This is the
required codimension-two bound in the three seed parameters, not merely
a dimension of the image. -/
theorem E_pullback_low (P:Fin 5→ℚ)(c r w:K)(hc:c≠0)(hr:r≠0)
    (hC:cube (fun i=>algebraMap ℚ K (P i))=0)
    (hq:polar (fun i=>algebraMap ℚ K (P i)) (Araw c r w)≠0)
    (h:let Q:=secant (Araw c r w) (fun i=>algebraMap ℚ K (P i))
      E1 Q∨E2 Q∨E3 Q):
    ∃ E:IntermediateField ℚ K,Algebra.trdeg ℚ E≤1∧c∈E∧r∈E∧w∈E:=by
  let T:Fin 5→K:=fun i=>algebraMap ℚ K (P i)
  let A:=Araw c r w
  let Q:=secant A T
  have hn:∃ i,Q i≠0:=by
    by_contra! H
    have E:=polar_sec_q A T hC
    change polar T Q= -(polar T A)^2 at E
    simp [polar,H] at E
    exact hq E
  obtain ⟨s,hs,L,hL,H⟩:=bad_low Q hn (seed_secant_cubic _ _ _ _ hC) h
  let Qn:Fin 5→K:=fun i=>Q i/s
  let B:=secant Qn T
  have HB:∀ i,B i∈L:=secant_mem L Qn T H (fun i=>L.algebraMap_mem _)
  have QEq:Q=fun i=>s*Qn i:=by
    funext i
    dsimp [Qn]
    field_simp [hs]
  have E:secant Q T=fun i=>s^2*B i:=by rw [QEq,secant_scale]
  have HA:secant Q T=fun i=> -(polar T A)^3*A i:=secant_twice A T hC
  let k:= -(polar T A)^3
  have hk:k≠0:=neg_ne_zero.mpr (pow_ne_zero _ hq)
  let v:=s^2/k
  have hv:v≠0:=div_ne_zero (pow_ne_zero _ hs) hk
  have HA':∀ i,Araw c r w i=v*B i:=by
    intro i
    have J:=congrFun (HA.symm.trans E) i
    change k*Araw c r w i=s^2*B i at J
    dsimp [v]
    field_simp [hk]
    linear_combination J
  obtain ⟨F,hF,hc,hr,hw⟩:=seed_low L c r w v hc hr hv B HB HA'
  exact ⟨F,hF.le.trans hL,hc,hr,hw⟩
#print axioms polar_mem
#print axioms secant_mem
#print axioms seed_low
#print axioms E_pullback_low
end D5AtlasInitialPullback




