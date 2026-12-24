import D5RayFirstSplitBox
import D5PadicSplitUnits
import D5IntegralTransfer
namespace D5RayFirstPadicBox
open D5PadicSplitUnits D5IntegralTransfer D5RayFirstSplitBox
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

/-- Exact first split-box delta in actual ℤp with residue 1. -/
theorem delta_actual (U V:ZP)(hU:IsUnit U)(hUV:PadicInt.toZMod U+PadicInt.toZMod V=0)
    (h2:(2:ZMod p)≠0):
    ∃ δ:ZP,IsUnit δ ∧ (δ:KP)^2= -(V:KP)/(U:KP) ∧ PadicInt.toZMod δ=1:=by
  have hU0:PadicInt.toZMod U≠0:=isUnit_iff_ne_zero.mp (hU.map _)
  have H:U^2+U*V∈(IsLocalRing.maximalIdeal ZP)^1:=by
    rw [pow_one,←PadicInt.ker_toZMod,RingHom.mem_ker,map_add,map_pow,map_mul]
    linear_combination PadicInt.toZMod U*hUV
  obtain ⟨j,hj,hjU,hcong⟩:=padic_split_root_deep U V U 1 (by decide) H h2 hU0
  let δ:=divUnit j U hU
  have hδ:IsUnit δ:=by unfold δ divUnit;exact hjU.mul (Units.isUnit _)
  have hJ:PadicInt.toZMod j=PadicInt.toZMod U:=
    D5PadicD2FullPhase.deep_to_residue 1 (by decide) j U (Ideal.Quotient.eq.mpr hcong)
  have hMap:(δ:KP)=(j:KP)/(U:KP):=by
    change PadicInt.Coe.ringHom δ=_
    unfold δ
    exact map_divUnit _ _ _ _
  have hJ2:(j:KP)^2= -(U:KP)*(V:KP):=by
    have HE:=congrArg (PadicInt.Coe.ringHom (p:=p)) hj
    rw [map_pow,map_mul,map_neg] at HE
    exact HE
  have hUne:(U:KP)≠0:=isUnit_iff_ne_zero.mp (hU.map (PadicInt.Coe.ringHom (p:=p)))
  refine ⟨δ,hδ,?_,?_⟩
  · rw [hMap,div_pow,hJ2]
    field_simp
  · unfold δ divUnit
    rw [map_mul,hJ]
    rw [←map_mul]
    have E:U*((hU.unit⁻¹:ZPˣ):ZP)=1:=by
      calc
        _=(hU.unit:ZP)*((hU.unit⁻¹:ZPˣ):ZP):=congrArg (fun x:ZP=>x*((hU.unit⁻¹:ZPˣ):ZP)) hU.unit_spec.symm
        _=1:=Units.mul_inv _
    rw [E,map_one]

/-- The actual residual half-lambda construction in the original
    split first box. The auxiliary scalar k has zero residue.
    All denominators are integral units and no independent λ at p'
    and q' is used. -/
theorem difference_integral (δ L t:ZP)(hδ:IsUnit δ)(hδ0:PadicInt.toZMod δ=1)
    (hL:IsUnit L)(ht:PadicInt.toZMod t=0)(h2:(2:ZMod p)≠0):
    ∃ p' q':ZP,
      (p':KP)=((L:KP)+(t:KP)/(L:KP))/2 ∧
      (q':KP)=((L:KP)-(t:KP)/(L:KP))/(2*(δ:KP)) ∧
      PadicInt.toZMod p'+PadicInt.toZMod q'=PadicInt.toZMod L ∧
      PadicInt.toZMod p'=PadicInt.toZMod q':=by
  let I:=divUnit t L hL
  have h2U:IsUnit (2:ZP):=unit_of_residue_ne_zero _ (by simpa only [map_ofNat] using h2)
  let p':=divUnit (L+I) 2 h2U
  let q':=divUnit (L-I) (2*δ) (h2U.mul hδ)
  have hI:(I:KP)=(t:KP)/(L:KP):=by
    change PadicInt.Coe.ringHom I= _
    unfold I
    exact map_divUnit _ _ _ _
  have hI0:PadicInt.toZMod I=0:=by simp [I,divUnit,ht]
  refine ⟨p',q',?_,?_,?_,?_⟩
  · change PadicInt.Coe.ringHom p'=_
    unfold p'
    rw [map_divUnit,map_add,map_ofNat]
    exact congrArg (fun x:KP=>((L:KP)+x)/2) hI
  · change PadicInt.Coe.ringHom q'=_
    unfold q'
    rw [map_divUnit,map_sub,map_mul,map_ofNat]
    exact congrArg (fun x:KP=>((L:KP)-x)/(2*(δ:KP))) hI
  · have hp2:PadicInt.toZMod p'*2=PadicInt.toZMod L:=by
      unfold p'
      rw [map_divUnit,map_add,hI0,add_zero,map_ofNat,div_mul_cancel₀ _ h2]
    have hq2:PadicInt.toZMod q'*2=PadicInt.toZMod L:=by
      unfold q'
      rw [map_divUnit,map_sub,hI0,sub_zero,map_mul,map_ofNat,hδ0,mul_one,div_mul_cancel₀ _ h2]
    apply mul_right_cancel₀ h2
    linear_combination hp2+hq2
  · unfold p' q'
    rw [map_divUnit,map_divUnit,map_add,map_sub,hI0,add_zero,sub_zero,map_mul,map_ofNat,hδ0,mul_one]
#print axioms delta_actual
#print axioms difference_integral
end D5RayFirstPadicBox
