import D5PhaseVector
import D5PhaseReplay
import D5ActualAdicPrecision
import D5ActualCommonScaleNat
namespace D5PhaseSync
open QuadraticAlgebra D5SixNormBridge D5PhasePolynomial D5PhaseBaseChange D5PhaseVector
open D5ActualCommonScale D5ActualAdicPrecision D5ActualGuard D5ActualCommonScaleNat

noncomputable def localVec (p:PrimePlace)(d A:ℚ)(w:Tri A)(eta:Q A)(x:Fin 6→ℤ_[p.val]):Fin 8→LF p:=
  let f:=Rat.castHom (LF p)
  phaseVec (f d) (f A) (Tmap f A w) (Qmap f A eta) (fun i=>(x i:LF p))

noncomputable def globalVec (d A R:ℚ)(w:Tri A)(eta:Q A)(x:Fin 6→ℤ):Fin 8→ℚ:=
  fun i=>phaseVec d A w eta (fun i=>(x i:ℚ)) i / R

theorem localVec_base_change (p:PrimePlace)(d A:ℚ)(w:Tri A)(eta:Q A)(x:Fin 6→ℤ):
    localVec p d A w eta (fun i=>(x i:ℤ_[p.val])) =
    fun i=>((phaseVec d A w eta (fun i=>(x i:ℚ)) i:ℚ):LF p):=by
  have H:=phaseVec_base_change (Rat.castHom (LF p)) d A w eta (fun i=>(x i:ℚ))
  unfold localVec
  have hc:(fun i:Fin 6=>(Rat.castHom (LF p)) (x i:ℚ))=(fun i=>((x i:ℤ_[p.val]):LF p)):=by
    funext i
    change (((x i:ℤ):ℚ):LF p)=_
    rw [Rat.cast_intCast,PadicInt.coe_intCast]
  rw [hc] at H
  exact H.symm

noncomputable def localScaled (p:PrimePlace)(d A R:ℚ)(w:Tri A)(eta:Q A)(x:Fin 6→ℤ_[p.val]):Fin 8→LF p:=
  fun i=>localVec p d A w eta x i/(R:LF p)

theorem scaled_base_change (p:PrimePlace)(d A R:ℚ)(w:Tri A)(eta:Q A)(x:Fin 6→ℤ):
    localScaled p d A R w eta (fun i=>(x i:ℤ_[p.val]))=
      fun i=>((globalVec d A R w eta x i:ℚ):LF p):=by
  unfold localScaled globalVec
  rw [localVec_base_change]
  funext i
  simp only [Rat.cast_div]

theorem localScaled_cont (p:PrimePlace)(d A R:ℚ)(w:Tri A)(eta:Q A):
    Continuous (localScaled p d A R w eta):=by
  exact phaseVec_scaled_continuous ((d:LF p)) ((A:LF p)) (R:LF p)
    (Tmap (Rat.castHom (LF p)) A w) (Qmap (Rat.castHom (LF p)) A eta)

def near (p:PrimePlace)(d A R:ℚ)(w:Tri A)(eta:Q A)
    (loc:Fin 6→ℤ_[p.val])(ε:ℝ)(y:Fin 6→ℤ_[p.val]):Prop:=
    dist (localScaled p d A R w eta y) (localScaled p d A R w eta loc)<ε

theorem near_precision (p:PrimePlace)(d A R:ℚ)(w:Tri A)(eta:Q A)
    (loc:Fin 6→ℤ_[p.val])(ε:ℝ)(hε:0<ε):
    ∃ n:ℕ,∀ y:Fin 6→ℤ_[p.val],
      (∀ i,PadicInt.toZModPow n (y i)=PadicInt.toZModPow n (loc i))→near p d A R w eta loc ε y:=
  residue_continuous_precision (localScaled p d A R w eta) loc (localScaled_cont p d A R w eta).continuousAt ε hε

/-- Same global rational δ and same ordinary R simultaneously generate
    the entire eight actual phase coordinates at every selected place,
    up to precisely the one allowed local unit multiplier. Local
    exact replay (already established from original norm data in
    D5PhaseReplay) is the only input beyond the fixed global w,eta. -/
theorem actual_phase_sync (ps:List PrimePlace)(hn:ps.Nodup)
    (d A:ℚ)(w:Tri A)(eta:Q A)
    (loc:∀ p:PrimePlace,Fin 6→ℤ_[p.val])(s:∀ p:PrimePlace,LU p)
    (target:∀ p:PrimePlace,Fin 8→LF p)(ε:PrimePlace→ℝ)
    (hε:∀ p:PrimePlace,0<ε p)
    (hs:∀ p,p∈ps→0≤v p (s p))
    (hrep:∀ p,p∈ps→localVec p d A w eta (loc p)=fun i=>((s p:LU p):LF p)*target p i):
    ∃ R:ℕ,0<R ∧ ∃ x:Fin 6→ℤ,
      IsUnit (mkSix d A (fun i=>(x i:ℚ))) ∧
      (∀ p,p∉ps→Padic.valuation (R:LF p)=0) ∧
      ∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,
        dist (fun i=>((globalVec d A (R:ℚ) w eta x i:ℚ):LF p))
          (fun i=>((u:ℤ_[p.val]):LF p)*target p i)<ε p:=by
  obtain ⟨R,hRpos,hR,hOut⟩:=actual_common_scale_integer ps hn s hs
  obtain ⟨x,hx,hNear⟩:=actual_simultaneous_delta_neighborhood ps hn d A loc
    (fun p y=>near p d A (R:ℚ) w eta (loc p) (ε p) y)
    (fun p=>near_precision p d A (R:ℚ) w eta (loc p) (ε p) (hε p))
  refine ⟨R,hRpos,x,hx,hOut,?_⟩
  intro p hp
  obtain ⟨u,hu⟩:=hR p hp
  refine ⟨u,?_⟩
  have H:=hNear p hp
  unfold near at H
  rw [scaled_base_change] at H
  have HR:localScaled p d A (R:ℚ) w eta (loc p)=fun i=>((u:ℤ_[p.val]):LF p)*target p i:=by
    unfold localScaled
    rw [hrep p hp]
    funext i
    rw [hu,Rat.cast_natCast]
    ring
  rw [HR] at H
  exact H

#print axioms localVec_base_change
#print axioms actual_phase_sync
end D5PhaseSync
