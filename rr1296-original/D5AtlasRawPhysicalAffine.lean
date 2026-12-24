import D5AtlasRawAffineDim
namespace D5AtlasRawPhysicalAffine
open D5AtlasRawAffineDim D5AtlasRawBoundaryDim D5AtlasRawSplitDim D5AtlasRawDeltaTorus
open D5AtlasRawPhysicalTorus D5PhasePolynomial D5SixNormBridge D5AtlasRawDeltaSplit QuadraticAlgebra
variable {K:Type}[Field K][CharZero K]
/-- Actual affine leading coefficient branch, e=s=0. Use the
    denominator-free common-scaled Lagrange weights
    (s-t,t-r,r-s); their constant and linear sums vanish exactly. -/
theorem physical_affine (d A j r s t:K)(hsum:r+s+t=0)(hpair:r*s+r*t+s*t=0)
    (hr:r^3=d)(hs:s^3=d)(ht:t^3=d)(hj:j^2= -A)
    (hj0:j≠0)(h1:s-r≠0)(h2:t-r≠0)(h3:t-s≠0)
    (hAC:IsAlgebraic ℚ A)(hjC:IsAlgebraic ℚ j)(hrC:IsAlgebraic ℚ r)(hsC:IsAlgebraic ℚ s)(htC:IsAlgebraic ℚ t)
    (w:Tri A)(eta:D5SixNormBridge.Q A)(x:Fin 6→K)
    (hk:∀ i,qEval A (-j) eta*evalThree A j r s t w i≠0)
    (hl:∀ i,qEval A j eta*evalThree A (-j) r s t w i≠0)
    (hkC:∀ i,IsAlgebraic ℚ (qEval A (-j) eta*evalThree A j r s t w i))
    (hlC:∀ i,IsAlgebraic ℚ (qEval A j eta*evalThree A (-j) r s t w i))
    (hm:QuadraticAlgebra.norm (lambdaPoly d A eta x)≠0)
    (he:(wPoly d A w eta x 2).re=0)(hs':(wPoly d A w eta x 2).im=0):
    ∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤4∧∀ i,x i∈L:=by
  let u:=evalThree A j r s t (inputTri A x)
  let v:=evalThree A (-j) r s t (inputTri A x)
  let k:Fin 3→K:=fun i=>qEval A (-j) eta*evalThree A j r s t w i
  let l:Fin 3→K:=fun i=>qEval A j eta*evalThree A (-j) r s t w i
  let W:=wPoly d A w eta x
  let R:Fin 3→K:=![r,s,t]
  let Lw:Fin 3→K:=![s-t,t-r,r-s]
  have Hp:=physical_monomials d A j r s t hsum hpair hr hs ht hj w eta x
  have Em:QuadraticAlgebra.norm (lambdaPoly d A eta x)=QuadraticAlgebra.norm eta*M u v:=Hp.1
  have HM:M u v≠0:=fun E=>hm (by rw [Em,E,mul_zero])
  have Huv:∀ i,u i≠0∧v i≠0:=by
    intro i
    fin_cases i
    · exact ⟨fun E=>HM (by change u 0=0 at E;simp [M,E]),fun E=>HM (by change v 0=0 at E;simp [M,E])⟩
    · exact ⟨fun E=>HM (by change u 1=0 at E;simp [M,E]),fun E=>HM (by change v 1=0 at E;simp [M,E])⟩
    · exact ⟨fun E=>HM (by change u 2=0 at E;simp [M,E]),fun E=>HM (by change v 2=0 at E;simp [M,E])⟩
  have HP:evalThree A j r s t W=P k u v:=funext Hp.2.1
  have HQ:evalThree A (-j) r s t W=Q l u v:=funext Hp.2.2
  have W2:W 2=0:=by ext <;> assumption
  have ER(z J:K):evalTri A z J W=qEval A J (W 0)+qEval A J (W 1)*z:=by
    simp only [evalTri,W2,qEval,re_zero,im_zero,mul_zero,add_zero]
    ring
  have Hplus:∀ i,P k u v i=qEval A j (W 0)+qEval A j (W 1)*R i:=by
    intro i
    rw [←HP]
    fin_cases i
    · exact ER r j
    · exact ER s j
    · exact ER t j
  have Hminus:∀ i,Q l u v i=qEval A (-j) (W 0)+qEval A (-j) (W 1)*R i:=by
    intro i
    rw [←HQ]
    fin_cases i
    · exact ER r (-j)
    · exact ER s (-j)
    · exact ER t (-j)
  have Hq:Lw 0*Q l u v 0+Lw 1*Q l u v 1+Lw 2*Q l u v 2=0:=by
    rw [Hminus 0,Hminus 1,Hminus 2]
    simp [Lw,R]
    ring
  have hRC:∀ i,IsAlgebraic ℚ (R i):=by intro i;fin_cases i <;> assumption
  have hLC:∀ i,IsAlgebraic ℚ (Lw i):=by
    intro i;fin_cases i
    · exact hsC.sub htC
    · exact htC.sub hrC
    · exact hrC.sub hsC
  have hLw:Lw 0≠0:=by change s-t≠0;exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h3))
  obtain ⟨L,hL,hC,hU,hV⟩:=affine_dim R k l Lw u v (qEval A j (W 0)) (qEval A j (W 1))
    h1 h2 hRC hkC hlC hLC hk hl hLw Huv Hplus Hq
  exact ⟨L,hL,original_in_field L A j r s t (hC _ hAC) (hC _ hjC) (hC _ hrC) (hC _ hsC) (hC _ htC) hj0 h1 h2 h3 x hU hV⟩
#print axioms physical_affine
end D5AtlasRawPhysicalAffine

