import D5PhaseSyncNorms
import D5GlobalEtaSameTarget
namespace D5GlobalPhaseTransfer
open Polynomial QuadraticAlgebra D5NormCoeffExact D5SixNormBridge D5SixNormLaws D5PhasePolynomial
open D5PhaseReplay D5PhaseBaseChange D5ActualGuard D5PhaseSyncNorms D5ActualCommonScale
open D5GeneralCubicRepr D5PhaseVectorReplay D5PhaseSync

variable {K:Type*}[Field K]

theorem phi_surj (d A:K):Function.Surjective (phi d A):=by
  intro u
  obtain ⟨r,a,e,h⟩:=cubic_repr (QuadraticAlgebra.C d:Q A) u
  let t:Tri A:=![r,a,e]
  refine ⟨mkSix d A (triCoords A t),?_⟩
  rw [phi_input,input_coords]
  exact h.symm

theorem phi_unit_reflect (d A:K)(x:Six d A)(hx:IsUnit (phi d A x)):IsUnit x:=by
  let e:=RingEquiv.ofBijective (phi d A) ⟨phi_inj d A,phi_surj d A⟩
  have H:=hx.map e.symm.toRingHom
  change IsUnit (e.symm (e x)) at H
  rw [e.symm_apply_apply] at H
  exact H

theorem seed_norm (d A:K)(w:Tri A):
    sixNorm d A (mkSix d A (triCoords A w))=triNorm d A w:=by
  rw [phase_norm,input_coords]

theorem local_seed_norm (p:PrimePlace)(d A:ℚ)(w:Tri A):
    sixNorm (d:LF p) (A:LF p) (localSeed p d A w)=
      localEta p A (triNorm d A w):=by
  let t:Tri (A:LF p):=Tmap (Rat.castHom (LF p)) A w
  have h1:sixNorm (d:LF p) (A:LF p) (localSeed p d A w)=triNorm (d:LF p) (A:LF p) t:=seed_norm _ _ _
  have h2:triNorm (d:LF p) (A:LF p) t=localEta p A (triNorm d A w):=(Tmap_norm (Rat.castHom (LF p)) d A w).symm
  exact h1.trans h2

theorem local_seed_unit (p:PrimePlace)(d A:ℚ)(w:Tri A)
    (hw:IsUnit (mkSix d A (triCoords A w))):IsUnit (localSeed p d A w):=by
  have h:IsUnit (triNorm d A w):=by
    rw [←seed_norm d A w]
    exact hw.map (sixNorm d A)
  have H:=h.map (Qmap (Rat.castHom (LF p)) A)
  rw [Tmap_norm] at H
  let t:Tri (A:LF p):=Tmap (Rat.castHom (LF p)) A w
  have Ht:IsUnit (liftTri (d:LF p) (A:LF p) t):=
    D5CubicAdjActual.quad_unit (QuadraticAlgebra.C (d:LF p)) (t 0) (t 1) (t 2) H
  apply phi_unit_reflect
  have Hphi:phi (d:LF p) (A:LF p) (localSeed p d A w)=liftTri (d:LF p) (A:LF p) t:=by
    calc
      _ = liftTri (d:LF p) (A:LF p) (inputTri (A:LF p) (triCoords (A:LF p) t)):=phi_input _ _ _
      _ = _ := congrArg (liftTri (d:LF p) (A:LF p)) (input_coords (A:LF p) t)
  exact Hphi.symm ▸ Ht

/-- One global original wstar and eta0 give automatically the same
    actual phase equation and unit hypotheses at every place. -/
theorem local_phase_from_global (p:PrimePlace)(d A:ℚ)(w:Tri A)(eta H0:Q A)
    (h:triNorm d A w*star eta=H0*eta):
    sixNorm (d:LF p) (A:LF p) (localSeed p d A w)*star (localEta p A eta)=
      localEta p A H0*localEta p A eta:=by
  rw [local_seed_norm]
  let f:=Rat.castHom (LF p)
  change Qmap f A (triNorm d A w)*star (Qmap f A eta)=Qmap f A H0*Qmap f A eta
  rw [←Qmap_star,←map_mul,h,map_mul]

theorem normData_from_global (p:PrimePlace)(d A:ℚ)(w:Tri A)(eta H0:Q A)
    (hw:IsUnit (mkSix d A (triCoords A w)))(he:IsUnit eta)(hh:IsUnit H0)
    (hphase:triNorm d A w*star eta=H0*eta)
    (vt:Tri (A:LF p))(L:Q (A:LF p))(hL:IsUnit L)
    (hW:localTarget p d A vt*star (localTarget p d A vt)=
      (scalar (d:LF p) (A:LF p) L*star (scalar (d:LF p) (A:LF p) L))*
      (localSeed p d A w*star (localSeed p d A w)))
    (hN:sixNorm (d:LF p) (A:LF p) (localTarget p d A vt)=
      (L*star L)*L*(localEta p A H0)):
    NormData p d A w eta vt L (localEta p A H0):=
  ⟨local_seed_unit p d A w hw,hL,he.map (Qmap (Rat.castHom (LF p)) A),hh.map (Qmap (Rat.castHom (LF p)) A),hW,hN,local_phase_from_global p d A w eta H0 hphase⟩

/-- Same-target global synchronization. The local source data
    now need only contain the actual unit lambda and the two true
    norm equations; all global phase and unit premises are transported
    automatically, with NO per-place copied phase premise. -/
theorem actual_sync_from_global_phase (ps:List PrimePlace)(hn:ps.Nodup)
    (d A:ℚ)(hd:d≠0)(hA:A≠0)(w:Tri A)(eta H0:Q A)
    (hw:IsUnit (mkSix d A (triCoords A w)))(he:IsUnit eta)(hh:IsUnit H0)
    (hphase:triNorm d A w*star eta=H0*eta)
    (vt:∀ p:PrimePlace,Tri (A:LF p))
    (L:∀ p:PrimePlace,Q (A:LF p))
    (hL:∀ p,p∈ps→IsUnit (L p))
    (hW:∀ p,p∈ps→localTarget p d A (vt p)*star (localTarget p d A (vt p))=
      (scalar (d:LF p) (A:LF p) (L p)*star (scalar (d:LF p) (A:LF p) (L p)))*
      (localSeed p d A w*star (localSeed p d A w)))
    (hN:∀ p,p∈ps→sixNorm (d:LF p) (A:LF p) (localTarget p d A (vt p))=
      ((L p)*star (L p))*(L p)*(localEta p A H0))
    (ε:PrimePlace→ℝ)(hε:∀ p,0<ε p):
    ∃ R:ℕ,0<R ∧ ∃ x:Fin 6→ℤ,
      IsUnit (mkSix d A (fun i=>(x i:ℚ))) ∧
      (∀ p,p∉ps→Padic.valuation (R:LF p)=0) ∧
      ∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,
        dist (fun i=>((globalVec d A (R:ℚ) w eta x i:ℚ):LF p))
          (fun i=>((u:ℤ_[p.val]):LF p)*targetVec (A:LF p) (vt p) (L p) i)<ε p :=
  actual_sync_from_norms ps hn d A hd hA w eta vt L
    (fun p=>localEta p A H0)
    (fun p hp=>normData_from_global p d A w eta H0 hw he hh hphase (vt p) (L p) (hL p hp) (hW p hp) (hN p hp))
    ε hε

#print axioms phi_surj
#print axioms local_seed_unit
#print axioms actual_sync_from_global_phase
end D5GlobalPhaseTransfer
