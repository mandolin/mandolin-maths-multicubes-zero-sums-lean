import D5PhaseSync
import D5PhaseVectorReplay
import D5IntegralizeR
namespace D5PhaseSyncNorms
open QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5PhasePolynomial D5PhaseBaseChange
open D5PhaseReplay D5ActualGuard D5ActualCommonScale D5PhaseVectorReplay D5PhaseSync
noncomputable def localSeed (p:PrimePlace)(d A:ℚ)(w:Tri A):Six (d:LF p) (A:LF p):=
  mkSix (d:LF p) (A:LF p)
    (triCoords (A:LF p) (Tmap (Rat.castHom (LF p)) A w))

noncomputable def localTarget (p:PrimePlace)(d A:ℚ)(w:Tri (A:LF p)):Six (d:LF p) (A:LF p):=
  mkSix (d:LF p) (A:LF p) (triCoords (A:LF p) w)

noncomputable def localEta (p:PrimePlace)(A:ℚ)(eta:Q A):Q (A:LF p):=
  Qmap (Rat.castHom (LF p)) A eta

/-- Ordinary original norm data at this actual place. Every condition
    uses the SAME globally given wstar and eta via explicit base change. -/
def NormData (p:PrimePlace)(d A:ℚ)(w:Tri A)(eta:Q A)
    (vt:Tri (A:LF p))(L H0:Q (A:LF p)):Prop:=
  let D:LF p:=d
  let AA:LF p:=A
  let W:=localSeed p d A w
  let V:=localTarget p d A vt
  let E:=localEta p A eta
  IsUnit W ∧ IsUnit L ∧ IsUnit E ∧ IsUnit H0 ∧
    V*star V=(scalar D AA L*star (scalar D AA L))*(W*star W) ∧
    sixNorm D AA V=(L*star L)*L*H0 ∧
    sixNorm D AA W*star E=H0*E

theorem actual_local_inverse_vec (p:PrimePlace)(d A:ℚ)(hd:d≠0)(hA:A≠0)
    (w:Tri A)(eta:Q A)(vt:Tri (A:LF p))(L H0:Q (A:LF p))
    (h:NormData p d A w eta vt L H0):
    ∃ x:Fin 6→ℤ_[p.val],∃ s:LU p,0≤v p s ∧
      localVec p d A w eta x=fun i=>((s:LU p):LF p)*targetVec (A:LF p) vt L i:=by
  let D:LF p:=d
  let AA:LF p:=A
  let W:=localSeed p d A w
  let V:=localTarget p d A vt
  let E:=localEta p A eta
  rcases h with ⟨hW,hL,hE,hH0,hNorm,hDet,hStar⟩
  have hD:D≠0:=by change ((d:ℚ):LF p)≠0;exact_mod_cast hd
  have hAA:AA≠0:=by change ((A:ℚ):LF p)≠0;exact_mod_cast hA
  obtain ⟨δ,R,r,a,e,g,b,s,hδ,hRn,hRv,hInt,hReplay,hPhase⟩:=
    D5IntegralizeR.padic_inverse_nonnegative_R D AA hD hAA (by norm_num) (by norm_num)
      W V L E H0 hW hL hE hH0 hNorm hDet hStar
  let x:Fin 6→ℤ_[p.val]:=![r,a,e,g,b,s]
  have hδeq:δ=mkSix D AA (fun i=>(x i:LF p)):=hInt
  rw [hδeq] at hδ hReplay hPhase
  let wt:Tri AA:=Tmap (Rat.castHom (LF p)) A w
  have hwphi:phi D AA W=liftTri D AA wt:=by
    calc
      _ = liftTri D AA (inputTri AA (triCoords AA wt)):=phi_input D AA _
      _ = _ := congrArg (liftTri D AA) (input_coords AA wt)
  have hvphi:phi D AA V=liftTri D AA vt:=by
    unfold V localTarget
    rw [phi_input,input_coords]
  have H:=actual_phaseVec_replay D AA W V wt vt hwphi hvphi E L (fun i=>(x i:LF p)) R hδ hReplay hPhase
  refine ⟨x,Units.mk0 R hRn,hRv,?_⟩
  exact H

/-- Main same-target outer synchronization, conditional only on the
    actual norm data. Once the original Hasse witness and the per-place
    norm solution are supplied, the common positive integer R and one
    original six-dimensional rational unit δ are obtained, with all
    local eight-coordinate outputs in the required simultaneous
    neighborhoods, up to a local unit common to w and lambda. -/
theorem actual_sync_from_norms (ps:List PrimePlace)(hn:ps.Nodup)
    (d A:ℚ)(hd:d≠0)(hA:A≠0)(w:Tri A)(eta:Q A)
    (vt:∀ p:PrimePlace,Tri (A:LF p))
    (L H0:∀ p:PrimePlace,Q (A:LF p))
    (hN:∀ p,p∈ps→NormData p d A w eta (vt p) (L p) (H0 p))
    (ε:PrimePlace→ℝ)(hε:∀ p,0<ε p):
    ∃ R:ℕ,0<R ∧ ∃ x:Fin 6→ℤ,
      IsUnit (mkSix d A (fun i=>(x i:ℚ))) ∧
      (∀ p,p∉ps→Padic.valuation (R:LF p)=0) ∧
      ∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,
        dist (fun i=>((globalVec d A (R:ℚ) w eta x i:ℚ):LF p))
          (fun i=>((u:ℤ_[p.val]):LF p)*targetVec (A:LF p) (vt p) (L p) i)<ε p:=by
  classical
  have H:∀ p:PrimePlace,∃ x:Fin 6→ℤ_[p.val],∃ s:LU p,
    (p∈ps→0≤v p s) ∧
    (p∈ps→localVec p d A w eta x=fun i=>((s:LU p):LF p)*targetVec (A:LF p) (vt p) (L p) i):=by
    intro p
    by_cases hp:p∈ps
    · obtain ⟨x,s,hs,hr⟩:=actual_local_inverse_vec p d A hd hA w eta (vt p) (L p) (H0 p) (hN p hp)
      exact ⟨x,s,fun _=>hs,fun _=>hr⟩
    · exact ⟨fun _=>0,1,fun h=>False.elim (hp h),fun h=>False.elim (hp h)⟩
  choose x s H using H
  exact actual_phase_sync ps hn d A w eta x s
    (fun p=>targetVec (A:LF p) (vt p) (L p)) ε hε
    (fun p hp=>(H p).1 hp) (fun p hp=>(H p).2 hp)

#print axioms actual_local_inverse_vec
#print axioms actual_sync_from_norms
end D5PhaseSyncNorms
