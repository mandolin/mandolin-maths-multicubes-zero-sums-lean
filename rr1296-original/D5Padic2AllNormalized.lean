import D5Padic2K2Negative
import D5SmallPrimeNormClass
import D5SmallPrimeTwoCases
namespace D5Padic2AllNormalized
open Polynomial QuadraticAlgebra D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge
open D5Padic2K2Integral D5Padic2K2Negative D5SmallPrimeNormClass D5SmallPrimeTwoCases D5TwoK2Actual
open D5SplitBetaNoGuard D5PadicSplitUnits D5IntegralTransfer
variable [Fact (Nat.Prime 2)]
local notation "ZP" => ℤ_[2]
local notation "KP" => ℚ_[2]

/-- Original normalized p2 k=2 case: the original c=-4/3 is not a unit.
    Divide the total norm witness by 2, solve at c'=-1/3, then scale
    the six-dimensional witness by 2, without changing target z. -/
theorem k2_original (r:ZP)(Z h k:KP)
    (hk:(r+1).valuation=2)(hN:r+1≠0)
    (hz:Z^3-(-(((r:KP)^3+1)/4))≠0)
    (hH:h^2+(r:KP)*k^2=(-4/3)*(Z^3-(-(((r:KP)^3+1)/4)))):
    ∃ w:Six (-(((r:KP)^3+1)/4)) (r:KP),w*star w=beta (-(((r:KP)^3+1)/4)) (r:KP) (-4/3) Z:=by
  obtain ⟨u,d,hu,hd,hu4,hd4,_,_,_⟩:=two_k2_actual r hk hN
  let q:=hu.unit
  have hqu:(q:ZP)=u:=hu.unit_spec
  have h4:4*((q:ZP):KP)=(r:KP)+1:=by
    rw [hqu]
    change 4*PadicInt.Coe.ringHom u=PadicInt.Coe.ringHom r+1
    simpa only [map_mul,map_add,map_one,map_ofNat] using congrArg (PadicInt.Coe.ringHom (p:=2)) hu4
  have hD:(d:KP)= -(((r:KP)^3+1)/4):=by
    have E:=congrArg (PadicInt.Coe.ringHom (p:=2)) hd4
    simp only [map_mul,map_neg,map_add,map_pow,map_ofNat,map_one] at E
    change (4:KP)*(d:KP)= -((r:KP)^3+1) at E
    rw [←neg_div]
    apply (eq_div_iff (show (4:KP)≠0 by norm_num)).2
    linear_combination E
  have h3:(3:ZMod 2)≠0:=by change ¬((3:ℕ):ZMod 2)=0;rw [ZMod.natCast_eq_zero_iff];decide
  have hu3:IsUnit (3:ZP):=unit_of_residue_ne_zero _ (by rw [map_ofNat];exact h3)
  let c0:=divUnit (-1:ZP) 3 hu3
  have hc0:(c0:KP)= -1/3:=by
    change PadicInt.Coe.ringHom c0=_
    unfold c0
    rw [map_divUnit]
    simp only [map_neg,map_one,map_ofNat]
  have hc:IsUnit c0:=by unfold c0 divUnit;exact isUnit_one.neg.mul (Units.isUnit _)
  have hdc:PadicInt.toZMod d≠0:=isUnit_iff_ne_zero.mp (hd.map _)
  have hcc:PadicInt.toZMod c0≠0:=isUnit_iff_ne_zero.mp (hc.map _)
  rw [←hD] at hz hH ⊢
  have H:(h/2)^2+(r:KP)*(k/2)^2=(c0:KP)*(Z^3-(d:KP)):=by
    rw [hc0]
    linear_combination hH/4
  have E:∃ w:Six (d:KP) (r:KP),w*star w=beta (d:KP) (r:KP) (c0:KP) Z:=by
    by_cases HV:Padic.valuation Z<0
    · have HZ:Z≠0:=by intro E;rw [E,Padic.valuation_zero] at HV;omega
      exact k2_negative_seed d q (r:KP) (c0:KP) Z (h/2) (k/2) h4 hdc HZ HV H
    · let z:ZP:=⟨Z,(Padic.norm_le_one_iff_val_nonneg _).2 (by omega)⟩
      exact k2_integral_seed d c0 z q (r:KP) (h/2) (k/2) h4 hdc hcc hz H
  obtain ⟨w,hw⟩:=E
  let W:Six (d:KP) (r:KP):=⟨2*w.re,2*w.im⟩
  refine ⟨W,?_⟩
  have H0:=congrArg QuadraticAlgebra.re hw
  simp only [beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg] at H0
  have H1:AdjoinRoot.of (cubicP (d:KP)) (-4/3:KP)=4*AdjoinRoot.of _ (c0:KP):=by rw [←map_ofNat (AdjoinRoot.of _) 4,←map_mul,hc0];congr 1;ring
  ext
  · simp only [W,beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg,H1]
    linear_combination 4*H0
  · simp [W,beta,re_star,im_star] <;> ring

theorem padic2_normalized_seed (r:ZP)(Z h k:KP)(hr:(r:KP)≠0)
    (hz:Z^3-(-(((r:KP)^3+1)/4))≠0)
    (hH:h^2+(r:KP)*k^2=(-4/3)*(Z^3-(-(((r:KP)^3+1)/4))))
    (hRec:Irreducible (X^3-C (-(((r:KP)^3+1)/4)))→(¬∃ j:KP,j^2= -(r:KP))→CardTwo (-(((r:KP)^3+1)/4)) (r:KP)):
    ∃ w:Six (-(((r:KP)^3+1)/4)) (r:KP),w*star w=beta (-(((r:KP)^3+1)/4)) (r:KP) (-4/3) Z:=by
  rcases two_all_cases r with H|H|H
  · exact cubic_case_norm _ _ _ _ _ _ hr (by norm_num) (by norm_num) hz hH (hRec H)
  · obtain ⟨j,hj⟩:=H
    have hj':(j:KP)^2= -(r:KP):=by
      have E:=congrArg (PadicInt.Coe.ringHom (p:=2)) hj
      simp only [map_pow,map_neg] at E
      exact E
    have hjn:(j:KP)≠0:=by intro E;rw [E,zero_pow (by decide:2≠0)] at hj';exact hr (neg_eq_zero.mp hj'.symm)
    exact split_beta_seed _ _ _ _ (j:KP) (by norm_num) hj' hjn
  · exact k2_original r Z h k H.1 H.2 hz hH
#print axioms k2_original
#print axioms padic2_normalized_seed
end D5Padic2AllNormalized
