import D5AtlasRawLocalPointwise
import D5AtlasRawHdGuard
import D5SmallFieldIntegral
namespace D5AtlasRawLocalPhase
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawGuardGrid D5AtlasRawCenterGuards D5AtlasRawPickCenterBox
open D5AtlasRawJointSeed D5AtlasRawLocalTwo D5AtlasRawCubicChain D5AtlasRawNormReady D5AtlasRawLocalPointwise D5AtlasRawHdGuard
open D5RaySecondResidue D5RayMove D5ActualAllPlaces D5SixNormBridge D5OuterLocalBridge
open D5SmallFieldIntegral D5GlobalPhaseExact D5SixNormLaws QuadraticAlgebra
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
/-- All seven local INTEGRAL parameters and the one genuine raw
    target after both moves, in characteristic zero with every guard.
    At p≥5 the same raw W has its exact local scalar and SecondAt
    witness; at p2,3 the generic polynomial choice is sufficient for
    the prior small-prime theorem. Seed nonzeroness remains explicit. -/
theorem pointwise_ready_strong (P:Fin 5→ZP)
    (hC:cube (fun i=>(P i:KP))=0)
    (hG:guardPoly (fun i=>(P i:KP))≠0):
    ∃ c r w a b a2 k2:ZP,
      let Pk:Fin 5→KP:=fun i=>(P i:KP)
      let P0:=secant (Araw (c:KP) (r:KP) (w:KP)) Pk
      let Q:=rawFirst P0 (a:KP) (b:KP)
      let T:=seedTwo Pk (c:KP) (r:KP) (w:KP) (a:KP) (b:KP) (a2:KP) (k2:KP)
      scalarGuard Pk (c:KP) (r:KP) (w:KP)≠0∧
      firstG P0 (a:KP) (b:KP)≠0∧strongG Q (a2:KP) (k2:KP)≠0∧
      (5≤p→∃ t:KP,t≠0∧∃ W:Fin 5→ZP,(∀ i,T i=t*(W i:KP))∧
        SecondAt (fun i=>PadicInt.toZMod (W i))):=by
  let Pk:Fin 5→KP:=fun i=>(P i:KP)
  obtain ⟨ci,ri,wi,hS⟩:=choose_integer_seed Pk hG
  let c:ZP:=ci
  let r:ZP:=ri
  let w:ZP:=wi
  have hSeed:scalarGuard Pk (c:KP) (r:KP) (w:KP)≠0:=by simpa [c,r,w,PadicInt.coe_intCast] using hS
  let P0:=secant (Araw (c:KP) (r:KP) (w:KP)) Pk
  obtain ⟨hd,hq,hc,hr,hu,hv,hs,hK,hy,hN,hz⟩:=seed_unpack Pk (c:KP) (r:KP) (w:KP) hSeed
  by_cases h5:5≤p
  · have h2:(2:ZMod p)≠0:=by change ¬((2:ℕ):ZMod p)=0;rw [ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h3:(3:ZMod p)≠0:=by change ¬((3:ℕ):ZMod p)=0;rw [ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hCard:4<Fintype.card (ZMod p):=by rw [ZMod.card];omega
    obtain ⟨a,b,a2,k2,n,t,ht,W,hW,H⟩:=full_local_box P c r w hC ⟨hu,hv,hK⟩ h2 h3 hCard
    obtain ⟨a',b',a2',k2',ha,hb,ha2,hk2,hF,hS2⟩:=pick_two_strong P0 a b a2 k2 n hu hv hs hK hz
    obtain ⟨W',hres,Hraw⟩:=H P c r w a' b' a2' k2' (fun i=>rfl) rfl rfl rfl ha hb ha2 hk2
    refine ⟨c,r,w,a',b',a2',k2',hSeed,hF,hS2,?_⟩
    intro _
    refine ⟨t,ht,W',?_,?_⟩
    · intro i
      have E:=congrFun (seed_two_map (PadicInt.Coe.ringHom (p:=p)) P c r w a' b' a2' k2') i
      exact E.symm.trans (Hraw i)
    · rw [show (fun i=>PadicInt.toZMod (W' i))=(fun i=>PadicInt.toZMod (W i)) from funext hres]
      exact hW
  · obtain ⟨a,b,a2,k2,_,_,_,_,hF,hS2⟩:=pick_two_strong P0 0 0 0 0 0 hu hv hs hK hz
    exact ⟨c,r,w,a,b,a2,k2,hSeed,hF,hS2,fun E=>False.elim (h5 E)⟩


/-- The exact integral local phase coefficients and BOTH original
    physical norm equations for a single raw W. No global Hasse
    witness is needed to choose the local phase. -/
def Phase8 (T:Fin 5→KP)(x:Fin 8→ZP):Prop:=
  let d:=dRaw T
  let u:=U T
  let v:=V T
  let A:=u*v
  let c:KP:= -4/3
  let W:=localW d u v (x 0:KP) (x 1:KP) (x 2:KP) (x 3:KP) (x 4:KP) (x 5:KP)
  let L:=lambda u v (x 6:KP) (x 7:KP)
  let H0:Q A:=QuadraticAlgebra.C (c*v)*⟨v*Y T,X T⟩
  IsUnit L∧QuadraticAlgebra.norm L≠0∧((x 2:KP)*(x 4:KP)-(x 5:KP)*(x 1:KP))≠0∧
    W*star W=(scalar d A L*star (scalar d A L))*beta d A (c*v) (Z T)∧
    sixNorm d A W=(L*star L)*L*H0

theorem local_phase_from_ready (T:Fin 5→KP)(hC:cube T=0)
    (hD:dRaw T≠0)(hU:U T≠0)(hV:V T≠0)(hZ:Z T≠0)(hG:normGuard T≠0)
    (hRec:p=2∨p=3→LocalRec p)
    (hAt:5≤p→∃ s:KP,s≠0∧∃ W:Fin 5→ZP,
      (∀ i,T i=s*(W i:KP))∧SecondAt (fun i=>PadicInt.toZMod (W i))):
    ∃ x:Fin 8→ZP,Phase8 T x:=by
  obtain ⟨w,hW⟩:=norm_from_ready T hC hU hV hZ hG hRec hAt
  obtain ⟨hD0,hCon⟩:=true_pair_conic T hC
  have hz:(Z T)^3-dRaw T≠0:=sub_ne_zero.mpr (Ne.symm (d_z_ne T hG))
  obtain ⟨r,a,e,g,b,s,t,h,hL,hΔ,hW0,hN⟩:=field_phase_integral (dRaw T) (U T) (V T) (-4/3) (Z T) (X T) (Y T)
    hD hU hV (by norm_num) hz hCon w hW
  let L:=lambda (U T) (V T) (t:KP) (h:KP)
  have hM:QuadraticAlgebra.norm L≠0:=isUnit_iff_ne_zero.mp (hL.map QuadraticAlgebra.norm)
  refine ⟨![r,a,e,g,b,s,t,h],?_⟩
  exact ⟨hL,hM,hΔ,hW0,hN⟩

/-- Genuine all-prime local choice: one original P, one actual seed,
    two actual centers, and one simultaneous eight-integer local phase
    on the SAME raw integer-scale W. Both norm equations plus nonzero
    m and Delta. Only explicit seed-nonzero and LocalRec premises. -/
theorem pointwise_phase (P:Fin 5→ZP)
    (hC:cube (fun i=>(P i:KP))=0)
    (hG:guardPoly (fun i=>(P i:KP))≠0)
    (hRec:p=2∨p=3→LocalRec p):
    ∃ c r w a b a2 k2:ZP,
      let Pk:Fin 5→KP:=fun i=>(P i:KP)
      let P0:=secant (Araw (c:KP) (r:KP) (w:KP)) Pk
      let Q:=rawFirst P0 (a:KP) (b:KP)
      let T:=seedTwo Pk (c:KP) (r:KP) (w:KP) (a:KP) (b:KP) (a2:KP) (k2:KP)
      scalarGuard Pk (c:KP) (r:KP) (w:KP)≠0∧
      firstG P0 (a:KP) (b:KP)≠0∧strongG Q (a2:KP) (k2:KP)≠0∧
      ∃ x:Fin 8→ZP,Phase8 T x:=by
  obtain ⟨c,r,w,a,b,a2,k2,hSeed,hF,hS,hAt⟩:=pointwise_ready_strong P hC hG
  let Pk:Fin 5→KP:=fun i=>(P i:KP)
  let P0:=secant (Araw (c:KP) (r:KP) (w:KP)) Pk
  let Q:=rawFirst P0 (a:KP) (b:KP)
  let T:=seedTwo Pk (c:KP) (r:KP) (w:KP) (a:KP) (b:KP) (a2:KP) (k2:KP)
  obtain ⟨_,_,hB,_,_,_,_⟩:=first_unpack P0 (a:KP) (b:KP) hF
  obtain ⟨_,hU,hV,hZ,_,hN⟩:=second_unpack Q (a2:KP) (k2:KP) hB ((mul_ne_zero_iff.mp hS).1)
  have hD:dRaw T≠0:=d_from_strong Q (a2:KP) (k2:KP) hS
  have HT:cube T=0:=seed_two_true _ _ _ _ _ _ _ _ hC
  exact ⟨c,r,w,a,b,a2,k2,hSeed,hF,hS,local_phase_from_ready T HT hD hU hV hZ hN hRec hAt⟩
#print axioms pointwise_ready_strong
#print axioms local_phase_from_ready
#print axioms pointwise_phase
end D5AtlasRawLocalPhase

