import D5RaySecondReady
import D5HasseSeedFromAllPlaces
namespace D5RayFinalSameTarget
open D5RaySecondResidue D5RaySecondReady D5HasseSeedFromAllPlaces D5ActualAllPlaces D5IntegralTransfer D5PadicSplitUnits
open D5ActualLocalFivePlus
open Polynomial

/-- Final fixed ordered integer target W, all p≥5 true final residual
    readiness and exactly the two small-prime reciprocity interfaces
    imply RayConditions for rational original U,V,Z,d,c. -/
theorem final_ray_conditions (W:Fin 5→ℤ)(U V Z:ℤ)(d c:ℚ)
    (hU:U=W 0+W 2)(hV:V=W 1+W 3)(hZ:Z=W 4)
    (hUn:U≠0)(hVn:V≠0)
    (hD:4*d= -((U:ℚ)^3+(V:ℚ)^3))(hc:c= -4/3)
    (hAt:∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      5≤p→SecondAt (fun i=>(W i:ZMod p)))
    (hRec:∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      p=2∨p=3→LocalRec p):
    RayConditions d (U:ℚ) (V:ℚ) c (Z:ℚ):=by
  intro p hp
  letI:Fact p.Prime:=⟨hp⟩
  have H (h5:5≤p):OrderedTest (d:ℚ_[p]) (U:ℚ_[p]) (V:ℚ_[p]) (c:ℚ_[p]) (Z:ℚ_[p]) ∧
      OrderedTest (d:ℚ_[p]) (V:ℚ_[p]) (U:ℚ_[p]) (c:ℚ_[p]) (Z:ℚ_[p]):=by
    have h2:(2:ZMod p)≠0:=by change ¬((2:ℕ):ZMod p)=0;rw [ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h3:(3:ZMod p)≠0:=by change ¬((3:ℕ):ZMod p)=0;rw [ZMod.natCast_eq_zero_iff];exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h4:(4:ZMod p)≠0:=by rw [show (4:ZMod p)=(2:ZMod p)^2 by ring];exact pow_ne_zero _ h2
    have hu4:IsUnit (4:ℤ_[p]):=unit_of_residue_ne_zero _ (by rw [map_ofNat];exact h4)
    have hu3:IsUnit (3:ℤ_[p]):=unit_of_residue_ne_zero _ (by rw [map_ofNat];exact h3)
    let d0:=divUnit (-((U:ℤ_[p])^3+(V:ℤ_[p])^3)) 4 hu4
    let c0:=divUnit (-4:ℤ_[p]) 3 hu3
    have hD0:(d0:ℚ_[p])=(d:ℚ_[p]):=by
      change PadicInt.Coe.ringHom d0=_
      unfold d0
      rw [map_divUnit]
      simp only [map_neg,map_add,map_pow,map_ofNat,map_intCast]
      have E:4*(d:ℚ_[p])= -((U:ℚ_[p])^3+(V:ℚ_[p])^3):=by exact_mod_cast hD
      apply (div_eq_iff (show (4:ℚ_[p])≠0 by norm_num)).2
      linear_combination -E
    have hC0:(c0:ℚ_[p])=(c:ℚ_[p]):=by
      change PadicInt.Coe.ringHom c0=_
      unfold c0
      rw [map_divUnit]
      simp only [map_neg,map_ofNat]
      exact_mod_cast hc.symm
    have hDint:4*d0= -((U:ℤ_[p])^3+(V:ℤ_[p])^3):=by
      apply Subtype.coe_injective
      change 4*(d0:ℚ_[p])= -(((U:ℤ_[p]):ℚ_[p])^3+((V:ℤ_[p]):ℚ_[p])^3)
      rw [hD0]
      push_cast
      exact_mod_cast hD
    have hCbar:PadicInt.toZMod c0= -4/3:=by unfold c0;rw [map_divUnit,map_neg,map_ofNat,map_ofNat]
    have HAt:SecondAt (fun i=>PadicInt.toZMod (W i:ℤ_[p])):=by
      have E:(fun i=>PadicInt.toZMod (W i:ℤ_[p]))=(fun i=>(W i:ZMod p)):=by funext i;simp only [map_intCast]
      rw [E];exact hAt p hp h5
    have E:=second_to_ordered (fun i=>(W i:ℤ_[p])) d0 c0 (U:ℤ_[p]) (V:ℤ_[p]) (Z:ℤ_[p])
      (by exact_mod_cast hU) (by exact_mod_cast hV) (by exact_mod_cast hZ)
      (by exact PadicInt.coe_ne_zero.mpr (Int.cast_ne_zero.mpr hUn)) (by exact PadicInt.coe_ne_zero.mpr (Int.cast_ne_zero.mpr hVn)) hDint hCbar h2 HAt
    rw [hD0,hC0] at E
    simpa only [PadicInt.coe_intCast] using E
  refine ⟨hRec p hp,?_,?_⟩
  · intro h5 h
    exact (H h5).1
  · intro h5 h
    exact (H h5).2
#print axioms final_ray_conditions
end D5RayFinalSameTarget
