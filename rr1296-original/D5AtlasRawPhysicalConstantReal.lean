import D5AtlasRawTorusDim
namespace D5AtlasRawPhysicalConstantReal
open D5AtlasRawTorusDim D5AtlasRawBoundaryDim D5AtlasRawBoundaryFull
open D5AtlasRawSplitDim D5AtlasRawDeltaTorus D5AtlasRawDeltaDet D5AtlasRawPhysicalTorus
open D5PhasePolynomial D5SixNormBridge D5AtlasRawDeltaSplit QuadraticAlgebra
variable {K:Type}[Field K][CharZero K]
/-- Actual m≠0, e=a=0 branch of (e,Delta)=0:
    uniform coordinate-field bound, not just a torus surrogate. -/
theorem physical_constant_real (d A j r s t:K)(hsum:r+s+t=0)(hpair:r*s+r*t+s*t=0)
    (hr:r^3=d)(hs:s^3=d)(ht:t^3=d)(hj:j^2= -A)
    (hj0:j≠0)(h1:s-r≠0)(h2:t-r≠0)(h3:t-s≠0)
    (hAC:IsAlgebraic ℚ A)(hjC:IsAlgebraic ℚ j)(hrC:IsAlgebraic ℚ r)(hsC:IsAlgebraic ℚ s)(htC:IsAlgebraic ℚ t)
    (w:Tri A)(eta:D5SixNormBridge.Q A)(x:Fin 6→K)
    (hk:∀ i,qEval A (-j) eta*evalThree A j r s t w i≠0)
    (hkC:∀ i,IsAlgebraic ℚ (qEval A (-j) eta*evalThree A j r s t w i))
    (hlC:∀ i,IsAlgebraic ℚ (qEval A j eta*evalThree A (-j) r s t w i))
    (hm:QuadraticAlgebra.norm (lambdaPoly d A eta x)≠0)
    (he:(wPoly d A w eta x 2).re=0)(ha:(wPoly d A w eta x 1).re=0):
    ∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤4∧∀ i,x i∈L:=by
  let u:=evalThree A j r s t (inputTri A x)
  let v:=evalThree A (-j) r s t (inputTri A x)
  let k:Fin 3→K:=fun i=>qEval A (-j) eta*evalThree A j r s t w i
  let l:Fin 3→K:=fun i=>qEval A j eta*evalThree A (-j) r s t w i
  let W:=wPoly d A w eta x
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
  have ER(z:K):evalTri A z j W+evalTri A z (-j) W=2*(W 0).re:=by
    change (W 2).re=0 at he
    change (W 1).re=0 at ha
    simp only [evalTri,qEval,he,ha]
    ring
  have Hreal:∀ i,P k u v i+Q l u v i=2*(W 0).re:=by
    intro i
    rw [←HP,←HQ]
    fin_cases i
    · exact ER r
    · exact ER s
    · exact ER t
  obtain ⟨L,hL,hC,hU,hV⟩:=constant_real_dim k l u v (W 0).re hkC hlC hk Huv Hreal
  exact ⟨L,hL,original_in_field L A j r s t (hC _ hAC) (hC _ hjC) (hC _ hrC) (hC _ hsC) (hC _ htC) hj0 h1 h2 h3 x hU hV⟩
#print axioms physical_constant_real
end D5AtlasRawPhysicalConstantReal


