import D5AtlasRawPickCenterBox
import D5AtlasRawGuardGrid
import D5AtlasRawCubicChain
namespace D5AtlasRawLocalPointwise
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawGuardGrid D5AtlasRawCenterGuards D5AtlasRawPickCenterBox
open D5AtlasRawJointSeed D5AtlasRawLocalTwo D5AtlasRawCubicChain D5AtlasRawNormReady
open D5RaySecondResidue D5RayMove D5ActualAllPlaces D5SixNormBridge D5OuterLocalBridge
variable {K:Type*}[Field K]
theorem seed_unpack (P:Fin 5→K)(c r w:K)(H:scalarGuard P c r w≠0):
    let A:=Araw c r w
    let Q:=secant A P
    polar A P≠0∧polar P A≠0∧c≠0∧r≠0∧Q 0+Q 1≠0∧Q 2+Q 3≠0∧
    (Q 0+Q 1)+(Q 2+Q 3)≠0∧
    (Q 0+Q 1)*(Q 0-Q 1)^2+(Q 2+Q 3)*(Q 2-Q 3)^2≠0∧
    Q 1+Q 2≠0∧((Q 0+Q 1)+(Q 2+Q 3))^3+4*(Q 4)^3≠0∧Q 4≠0:=by
  simp only [scalarGuard,mul_ne_zero_iff] at H
  dsimp
  tauto

variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
/-- All seven local INTEGRAL parameters and the one genuine raw
    target after both moves, in characteristic zero with every guard.
    At p≥5 the same raw W has its exact local scalar and SecondAt
    witness; at p2,3 the generic polynomial choice is sufficient for
    the prior small-prime theorem. Seed nonzeroness remains explicit. -/
theorem pointwise_ready (P:Fin 5→ZP)
    (hC:cube (fun i=>(P i:KP))=0)
    (hG:guardPoly (fun i=>(P i:KP))≠0):
    ∃ c r w a b a2 k2:ZP,
      let Pk:Fin 5→KP:=fun i=>(P i:KP)
      let P0:=secant (Araw (c:KP) (r:KP) (w:KP)) Pk
      let Q:=rawFirst P0 (a:KP) (b:KP)
      let T:=seedTwo Pk (c:KP) (r:KP) (w:KP) (a:KP) (b:KP) (a2:KP) (k2:KP)
      scalarGuard Pk (c:KP) (r:KP) (w:KP)≠0∧
      firstG P0 (a:KP) (b:KP)≠0∧secondG Q (a2:KP) (k2:KP)≠0∧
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
    obtain ⟨a',b',a2',k2',ha,hb,ha2,hk2,hF,hS2⟩:=pick_two_in_box P0 a b a2 k2 n hu hv hs hK hz
    obtain ⟨W',hres,Hraw⟩:=H P c r w a' b' a2' k2' (fun i=>rfl) rfl rfl rfl ha hb ha2 hk2
    refine ⟨c,r,w,a',b',a2',k2',hSeed,hF,hS2,?_⟩
    intro _
    refine ⟨t,ht,W',?_,?_⟩
    · intro i
      have E:=congrFun (seed_two_map (PadicInt.Coe.ringHom (p:=p)) P c r w a' b' a2' k2') i
      exact E.symm.trans (Hraw i)
    · rw [show (fun i=>PadicInt.toZMod (W' i))=(fun i=>PadicInt.toZMod (W i)) from funext hres]
      exact hW
  · obtain ⟨a,b,a2,k2,_,_,_,_,hF,hS2⟩:=pick_two_in_box P0 0 0 0 0 0 hu hv hs hK hz
    exact ⟨c,r,w,a,b,a2,k2,hSeed,hF,hS2,fun E=>False.elim (h5 E)⟩

/-- Actual local norm witness for the one and same raw W, all p.
    The only two external inputs in this theorem are seed guard
    polynomial nonzeroness (ordinary geometry) and small-prime
    reciprocity. No global Hasse theorem used. -/
theorem pointwise_norm (P:Fin 5→ZP)
    (hC:cube (fun i=>(P i:KP))=0)
    (hG:guardPoly (fun i=>(P i:KP))≠0)
    (hRec:p=2∨p=3→LocalRec p):
    ∃ c r w a b a2 k2:ZP,
      let Pk:Fin 5→KP:=fun i=>(P i:KP)
      let P0:=secant (Araw (c:KP) (r:KP) (w:KP)) Pk
      let Q:=rawFirst P0 (a:KP) (b:KP)
      let T:=seedTwo Pk (c:KP) (r:KP) (w:KP) (a:KP) (b:KP) (a2:KP) (k2:KP)
      scalarGuard Pk (c:KP) (r:KP) (w:KP)≠0∧
      firstG P0 (a:KP) (b:KP)≠0∧secondG Q (a2:KP) (k2:KP)≠0∧
      ∃ v:Six (dRaw T) (U T*V T),v*star v=beta (dRaw T) (U T*V T) ((-4/3)*V T) (Z T):=by
  obtain ⟨c,r,w,a,b,a2,k2,hSeed,hF,hS,hAt⟩:=pointwise_ready P hC hG
  let Pk:Fin 5→KP:=fun i=>(P i:KP)
  let P0:=secant (Araw (c:KP) (r:KP) (w:KP)) Pk
  let Q:=rawFirst P0 (a:KP) (b:KP)
  let T:=seedTwo Pk (c:KP) (r:KP) (w:KP) (a:KP) (b:KP) (a2:KP) (k2:KP)
  obtain ⟨_,_,hB,_,_,_,_⟩:=first_unpack P0 (a:KP) (b:KP) hF
  obtain ⟨_,hU,hV,hZ,_,hN⟩:=second_unpack Q (a2:KP) (k2:KP) hB hS
  have HT:cube T=0:=seed_two_true _ _ _ _ _ _ _ _ hC
  have hNN:normGuard T≠0:=hN
  exact ⟨c,r,w,a,b,a2,k2,hSeed,hF,hS,norm_from_ready T HT hU hV hZ hNN hRec hAt⟩
#print axioms seed_unpack
#print axioms pointwise_ready
#print axioms pointwise_norm
end D5AtlasRawLocalPointwise

