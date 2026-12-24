import D5GlobalPhaseTransfer
import D5GlobalPhaseExact
namespace D5PhaseSyncHasse
open Polynomial QuadraticAlgebra D5NormCoeffExact D5SixNormBridge D5SixNormLaws D5PhasePolynomial
open D5PhaseReplay D5PhaseBaseChange D5ActualGuard D5PhaseSyncNorms D5ActualCommonScale
open D5GlobalPhaseTransfer D5PhaseVectorReplay D5PhaseSync D5GlobalPhaseExact
theorem actual_sync_from_same_Hasse (ps:List PrimePlace)(hn:ps.Nodup)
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
      (∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,
        dist (fun i=>((globalVec d A (R:ℚ) w eta x i:ℚ):LF p))
          (fun i=>((u:ℤ_[p.val]):LF p)*targetVec (A:LF p) (vt p) (L p) i)<ε p) ∧
      (let W:=wOut d A w eta (fun i=>(x i:ℚ)); let l:=lambdaPoly d A eta (fun i=>(x i:ℚ));
        W*star W=(scalar d A l*star (scalar d A l))*(mkSix d A (triCoords A w)*star (mkSix d A (triCoords A w))) ∧
        sixNorm d A W=(l*star l)*l*(QuadraticAlgebra.C C0*H)):=by
  let Wstar:=mkSix d A (triCoords A w)
  let H0:Q A:=QuadraticAlgebra.C C0*H
  letI:Infinite ℚ:=Infinite.of_injective (Nat.cast:ℕ→ℚ) Nat.cast_injective
  obtain ⟨hw,hh,eta,he,hphase⟩:=D5GlobalEtaSameTarget.eta0_same_W d A C0 Z hA (by norm_num) hC hZ H hH Wstar hBase
  have Hphase:triNorm d A w*star eta=H0*eta:=by
    rw [←seed_norm]
    exact hphase
  obtain ⟨R,hR,x,hx,hOut,hNear⟩:=
    actual_sync_from_global_phase ps hn d A hd hA w eta H0 hw he hh Hphase vt L hL hW hN ε hε
  have hphi:phi d A Wstar=liftTri d A w:=by
    unfold Wstar
    rw [phi_input,input_coords]
  exact ⟨eta,he,R,hR,x,hx,hOut,hNear,actual_global_phase_norm d A Wstar w hphi eta H0 he hphase (fun i=>(x i:ℚ)) hx⟩

#print axioms actual_sync_from_same_Hasse
end D5PhaseSyncHasse
