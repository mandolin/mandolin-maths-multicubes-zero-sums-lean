import D5NormalizedPhase
namespace D5FinalOuterPhase
open Polynomial QuadraticAlgebra D5NormCoeffExact D5SixNormBridge D5SixNormLaws D5PhasePolynomial
open D5PhaseReplay D5ActualGuard D5PhaseSyncNorms D5ActualCommonScale
open D5PhaseVectorReplay D5PhaseSync D5GlobalPhaseExact D5NormalizedPhase

/-- Actual global normalized same-target output: the exact rational
    eight-vector used at every local place also satisfies both original
    norm equations as one six-dimensional algebra element. -/
theorem actual_outer_phase (ps:List PrimePlace)(hn:ps.Nodup)
    (d A C0 Z:ℚ)(hd:d≠0)(hA:A≠0)(hC:C0≠0)(hZ:Z^3-d≠0)
    (H:Q A)(hH:QuadraticAlgebra.norm H=C0*(Z^3-d))
    (w:Tri A)
    (hBase:let W:=mkSix d A (triCoords A w)
      W*star W=⟨AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)),0⟩)
    (vt:∀ p:PrimePlace,Tri (A:LF p))
    (L:∀ p:PrimePlace,Q (A:LF p))
    (hL:∀ p,p∈ps→IsUnit (L p))
    (hW:∀ p,p∈ps→localTarget p d A (vt p)*star (localTarget p d A (vt p))=
      (scalar (d:LF p) (A:LF p) (L p)*star (scalar (d:LF p) (A:LF p) (L p)))*
      (localSeed p d A w*star (localSeed p d A w)))
    (hN:∀ p,p∈ps→sixNorm (d:LF p) (A:LF p) (localTarget p d A (vt p))=
      ((L p)*star (L p))*(L p)*(localEta p A ((QuadraticAlgebra.C C0:Q A)*H)))
    (ε:PrimePlace→ℝ)(hε:∀ p,0<ε p):
    ∃ eta:Q A,IsUnit eta ∧ ∃ R:ℕ,0<R ∧ ∃ x:Fin 6→ℤ,
      IsUnit (mkSix d A (fun i=>(x i:ℚ))) ∧
      (∀ p,p∉ps→Padic.valuation (R:LF p)=0) ∧
      ∃ W:Tri A,∃ l:Q A,
        globalVec d A (R:ℚ) w eta x=targetVec A W l ∧
        (∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,
          dist (fun i=>((targetVec A W l i:ℚ):LF p))
            (fun i=>((u:ℤ_[p.val]):LF p)*targetVec (A:LF p) (vt p) (L p) i)<ε p) ∧
        (mkSix d A (triCoords A W))*star (mkSix d A (triCoords A W))=
          (scalar d A l*star (scalar d A l))*
          (mkSix d A (triCoords A w)*star (mkSix d A (triCoords A w))) ∧
        sixNorm d A (mkSix d A (triCoords A W))=(l*star l)*l*(QuadraticAlgebra.C C0*H):=by
  obtain ⟨eta,he,R,hR,x,hx,hOut,hNear,hExact⟩:=
    D5PhaseSyncHasse.actual_sync_from_same_Hasse ps hn d A C0 Z hd hA hC hZ H hH w hBase vt L hL hW hN ε hε
  let W0:=wOut d A w eta (fun i=>(x i:ℚ))
  let l0:=lambdaPoly d A eta (fun i=>(x i:ℚ))
  let Wstar:=mkSix d A (triCoords A w)
  let H0:Q A:=QuadraticAlgebra.C C0*H
  have hs:=actual_phase_scale d A (R:ℚ)⁻¹ W0 Wstar l0 H0 hExact.1 hExact.2
  let W:=triScale A (QuadraticAlgebra.C (R:ℚ)⁻¹) (wPoly d A w eta (fun i=>(x i:ℚ)))
  let l:=QuadraticAlgebra.C (R:ℚ)⁻¹*l0
  have heq:globalVec d A (R:ℚ) w eta x=targetVec A W l:=globalVec_repr d A (R:ℚ) w eta x
  refine ⟨eta,he,R,hR,x,hx,hOut,W,l,heq,?_,?_⟩
  · rw [←heq]
    exact hNear
  · unfold W
    rw [scaledW_repr]
    exact hs

#print axioms actual_outer_phase
end D5FinalOuterPhase
