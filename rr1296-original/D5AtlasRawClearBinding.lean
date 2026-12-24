import D5AtlasRawScalePhase
namespace D5AtlasRawClearBinding
open D5AtlasRawClearCoeffs D5AtlasRawBoundaryFull D5AtlasRawMulMat D5AtlasRawIntegralPolys
open D5AtlasRawScalePhase D5PhasePolynomial D5SixNormBridge QuadraticAlgebra
def wDen (A:ℚ)(w:Tri A):ℕ:=denProd (coords A w)
def etaDen (A:ℚ)(eta:Q A):ℕ:=denProd (![eta.re,eta.im]:Fin 2→ℚ)
def wrZ (A:ℚ)(w:Tri A)(i:Fin 3):ℤ:=cleared (coords A w) (iu i)
def wiZ (A:ℚ)(w:Tri A)(i:Fin 3):ℤ:=cleared (coords A w) (iv i)
def erZ (A:ℚ)(eta:Q A):ℤ:=cleared (![eta.re,eta.im]:Fin 2→ℚ) 0
def eiZ (A:ℚ)(eta:Q A):ℤ:=cleared (![eta.re,eta.im]:Fin 2→ℚ) 1
theorem clear_w (A:ℤ)(w0:Tri (A:ℚ)):
    w (Int.castRingHom ℚ) A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0)=
      triScale (A:ℚ) (QuadraticAlgebra.C (wDen (A:ℚ) w0:ℚ)) w0:=by
  funext i
  ext
  · change (wrZ (A:ℚ) w0 i:ℚ)=_
    rw [wrZ,exact_clear]
    simp only [wDen,triScale,re_mul,re_C,im_C,mul_zero,zero_mul,add_zero]
    congr 1
    fin_cases i <;> rfl
  · change (wiZ (A:ℚ) w0 i:ℚ)=_
    rw [wiZ,exact_clear]
    simp only [wDen,triScale,im_mul,re_C,im_C,mul_zero,zero_mul,add_zero,zero_add]
    congr 1
    fin_cases i <;> rfl
theorem clear_eta (A:ℤ)(eta0:Q (A:ℚ)):
    eta (Int.castRingHom ℚ) A (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0)=
      QuadraticAlgebra.C (etaDen (A:ℚ) eta0:ℚ)*eta0:=by
  ext
  · change (erZ (A:ℚ) eta0:ℚ)=_
    rw [erZ,exact_clear]
    simp [etaDen,re_mul]
  · change (eiZ (A:ℚ) eta0:ℚ)=_
    rw [eiZ,exact_clear]
    simp [etaDen,im_mul]
theorem eval_clear (p:PZ ℤ)(x:Fin 6→ℤ):
    (MvPolynomial.eval x p:ℚ)=MvPolynomial.eval₂ (Int.castRingHom ℚ) (fun i=>(x i:ℚ)) p:=
  MvPolynomial.eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) x p
theorem bad_cleared_nonzero (d A:ℤ)(w0:Tri (A:ℚ))(eta0:Q (A:ℚ))
    (hd:d≠0)(hA:A≠0)(he:QuadraticAlgebra.norm eta0≠0)
    (hw:QuadraticAlgebra.norm (triNorm (d:ℚ) (A:ℚ) w0)≠0):
    D5AtlasRawGuardFamily.bad d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0)≠0:=by
  intro E
  have H:=D5AtlasRawGuardFamily.bad_eval (Int.castRingHom ℚ) d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0)
  rw [E,map_zero,clear_w,clear_eta,map_mul,norm_scalar] at H
  change 0=210*(d:ℚ)*(A:ℚ)*((etaDen (A:ℚ) eta0:ℚ)^2*QuadraticAlgebra.norm eta0)*QuadraticAlgebra.norm (triNorm (d:ℚ) (A:ℚ) (triScale (A:ℚ) (QuadraticAlgebra.C (wDen (A:ℚ) w0:ℚ)) w0)) at H
  rw [fixed_norm_scale] at H
  have hwd:(wDen (A:ℚ) w0:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt (denPos (coords (A:ℚ) w0)))
  have hed:(etaDen (A:ℚ) eta0:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt (denPos (![eta0.re,eta0.im]:Fin 2→ℚ)))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hd)) (by exact_mod_cast hA)) (mul_ne_zero (pow_ne_zero 2 hed) he)) (mul_ne_zero (pow_ne_zero 6 hwd) hw) H.symm
/-- Every guard value's exact scalar relation to the same physical
    rational normalized phase before the final original integer
    decode. No implicit cancellation of target or coordinate gcd. -/
theorem clear_scales (d A:ℤ)(w0:Tri (A:ℚ))(eta0:Q (A:ℚ))(R:ℕ)(hR:0<R)(x:Fin 6→ℤ):
    let xq:=fun i=>(x i:ℚ)
    let W:=triScale (A:ℚ) (QuadraticAlgebra.C (R:ℚ)⁻¹) (wPoly (d:ℚ) (A:ℚ) w0 eta0 xq)
    let L:=QuadraticAlgebra.C (R:ℚ)⁻¹*lambdaPoly (d:ℚ) (A:ℚ) eta0 xq
    let Dη:=etaDen (A:ℚ) eta0
    let Dw:=wDen (A:ℚ) w0
    (MvPolynomial.eval x (mP d A (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0)):ℚ)=
      ((Dη:ℚ)*R)^2*QuadraticAlgebra.norm L∧
    (MvPolynomial.eval x (deltaP d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0)):ℚ)=
      ((Dw:ℚ)*Dη*R)^2*D5AtlasRawDeltaDet.cross (A:ℚ) W∧
    (MvPolynomial.eval x (eP d A (wrZ (A:ℚ) w0) (wiZ (A:ℚ) w0) (erZ (A:ℚ) eta0) (eiZ (A:ℚ) eta0)):ℚ)=
      (Dw:ℚ)*Dη*R*(W 2).re:=by
  have hR0:(R:ℚ)≠0:=by exact_mod_cast (Nat.ne_of_gt hR)
  dsimp only
  rw [eval_clear,eval_clear,eval_clear,eval_m,eval_delta,eval_e,clear_w,clear_eta]
  exact normalize_scales (d:ℚ) (A:ℚ) (wDen (A:ℚ) w0:ℚ) (etaDen (A:ℚ) eta0:ℚ) (R:ℚ) hR0 w0 eta0 (fun i=>(x i:ℚ))
#print axioms clear_w
#print axioms clear_eta
#print axioms eval_clear
#print axioms bad_cleared_nonzero
#print axioms clear_scales
end D5AtlasRawClearBinding


