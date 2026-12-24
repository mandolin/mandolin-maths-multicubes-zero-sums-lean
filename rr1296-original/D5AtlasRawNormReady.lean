import D5AtlasRawOrderedScale
import D5AtlasRawCubicChain
import D5ActualAllPlaces
namespace D5AtlasRawNormReady
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawOrderedScale D5RaySecondResidue D5ActualAllPlaces
open D5ActualLocalFivePlus D5IntegralTransfer D5PadicSplitUnits D5SixNormBridge D5OuterLocalBridge
variable {K:Type*}[Field K][CharZero K]
def dRaw (W:Fin 5→K):K:= -((U W)^3+(V W)^3)/4
def normGuard (W:Fin 5→K):K:=(U W)^3+(V W)^3+4*(Z W)^3
theorem true_pair_conic (W:Fin 5→K)(hC:cube W=0):
    4*dRaw W= -((U W)^3+(V W)^3)∧
      V W*(Y W)^2+U W*(X W)^2=(-4/3:K)*((Z W)^3-dRaw W):=by
  constructor
  · unfold dRaw;ring
  · unfold cube at hC
    unfold dRaw U V X Y Z
    linear_combination (4/3:K)*hC
theorem d_z_ne (W:Fin 5→K)(h:normGuard W≠0):dRaw W≠(Z W)^3:=by
  intro E
  apply h
  unfold dRaw at E
  unfold normGuard
  linear_combination -4*E
theorem scale_U (W:Fin 5→K)(s:K):U (fun i=>s*W i)=s*U W:=by simp [U];ring
theorem scale_V (W:Fin 5→K)(s:K):V (fun i=>s*W i)=s*V W:=by simp [V];ring
theorem d_scale (W:Fin 5→K)(s:K):dRaw (fun i=>s*W i)=s^3*dRaw W:=by
  unfold dRaw
  rw [scale_U,scale_V]
  ring
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]

/-- The actual local pair order tests on the raw W come from a single
    normalized local witness; nothing is divided in original integer W.
    Leaves precisely the same dRaw, U,V,Z used by the actual norm. -/
theorem scaled_ready (W:Fin 5→ZP)(T:Fin 5→KP)(s:KP)(hs:s≠0)
    (H:∀ i,T i=s*(W i:KP))(hU:U T≠0)(hV:V T≠0)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)
    (hAt:SecondAt (fun i=>PadicInt.toZMod (W i))):
    OrderedTest (dRaw T) (U T) (V T) (-4/3) (Z T)∧
      OrderedTest (dRaw T) (V T) (U T) (-4/3) (Z T):=by
  let u:ZP:=U W
  let v:ZP:=V W
  let z:ZP:=Z W
  have h4:(4:ZMod p)≠0:=by rw [show (4:ZMod p)=(2:ZMod p)^2 by ring];exact pow_ne_zero _ h2
  have hu4:IsUnit (4:ZP):=unit_of_residue_ne_zero _ (by rw [map_ofNat];exact h4)
  have hu3:IsUnit (3:ZP):=unit_of_residue_ne_zero _ (by rw [map_ofNat];exact h3)
  let d0:=divUnit (-(u^3+v^3)) 4 hu4
  let c0:=divUnit (-4:ZP) 3 hu3
  have HU:U T=s*(u:KP):=by rw [show T=(fun i=>s*(W i:KP)) from funext H,scale_U];rfl
  have HV:V T=s*(v:KP):=by rw [show T=(fun i=>s*(W i:KP)) from funext H,scale_V];rfl
  have HZ:Z T=s*(z:KP):=H 4
  have hUn:(u:KP)≠0:=by intro E;exact hU (by rw [HU,E,mul_zero])
  have hVn:(v:KP)≠0:=by intro E;exact hV (by rw [HV,E,mul_zero])
  have hd0:(d0:KP)= -(((u:KP)^3+(v:KP)^3))/4:=by
    change PadicInt.Coe.ringHom d0=_
    unfold d0
    rw [map_divUnit]
    simp only [map_neg,map_add,map_pow,map_ofNat] <;> rfl
  have hc0:(c0:KP)= -4/3:=by
    change PadicInt.Coe.ringHom c0=_
    unfold c0
    rw [map_divUnit]
    simp only [map_neg,map_ofNat]
  have hDint:4*d0= -(u^3+v^3):=by
    apply Subtype.coe_injective
    change 4*(d0:KP)= -((u:KP)^3+(v:KP)^3)
    rw [hd0]
    ring
  have hCbar:PadicInt.toZMod c0= -4/3:=by unfold c0;rw [map_divUnit,map_neg,map_ofNat,map_ofNat]
  have HD:dRaw T=s^3*(d0:KP):=by rw [dRaw,HU,HV,hd0];ring
  have E:=raw_ordered W d0 c0 u v z rfl rfl rfl hUn hVn hDint hCbar h2 hAt s hs
  rw [←HD,←HU,←HV,←HZ,hc0] at E
  exact E

/-- Actual RAW norm witness in Qp, at p≥5 with a local projective
    readiness certificate or p=2,3 with the precisely stated local
    reciprocity law. The conic is derived from this SAME raw W. -/
theorem norm_from_ready (T:Fin 5→KP)(hC:cube T=0)
    (hU:U T≠0)(hV:V T≠0)(hZ:Z T≠0)(hG:normGuard T≠0)
    (hRec:p=2∨p=3→LocalRec p)
    (hAt:5≤p→∃ s:KP,s≠0∧∃ W:Fin 5→ZP,
      (∀ i,T i=s*(W i:KP))∧SecondAt (fun i=>PadicInt.toZMod (W i))):
    ∃ w:Six (dRaw T) (U T*V T),w*star w=beta (dRaw T) (U T*V T) ((-4/3)*V T) (Z T):=by
  have H (h5:5≤p):OrderedTest (dRaw T) (U T) (V T) (-4/3) (Z T)∧
      OrderedTest (dRaw T) (V T) (U T) (-4/3) (Z T):=by
    obtain ⟨s,hs,W,hW,hAtW⟩:=hAt h5
    have h2:(2:ZMod p)≠0:=by change ¬((2:ℕ):ZMod p)=0;rw [ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h3:(3:ZMod p)≠0:=by change ¬((3:ℕ):ZMod p)=0;rw [ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    exact scaled_ready W T s hs hW hU hV h2 h3 hAtW
  obtain ⟨hD,hCon⟩:=true_pair_conic T hC
  exact all_finite (dRaw T) (U T) (V T) (-4/3) (Z T) (X T) (Y T) hU hV hZ hD rfl (d_z_ne T hG) hCon hRec
    (fun h5 _=>(H h5).1) (fun h5 _=>(H h5).2)
#print axioms true_pair_conic
#print axioms d_z_ne
#print axioms scaled_ready
#print axioms norm_from_ready
end D5AtlasRawNormReady


