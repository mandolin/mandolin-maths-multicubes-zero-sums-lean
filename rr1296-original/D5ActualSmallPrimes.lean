import D5AllLocalOrder
import D5Padic2AllNormalized
namespace D5ActualSmallPrimes
open Polynomial D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge
open D5AllLocalOrder D5SmallPrimeNormClass D5PadicSplitUnits D5Padic2AllNormalized D5IntegralTransfer

theorem actual_padic2 [Fact (Nat.Prime 2)] (d U V c Z X Y:ℚ_[2])
    (hU:U≠0)(hV:V≠0)(hD:4*d= -(U^3+V^3))(hZ:d≠Z^3)(hc:c= -4/3)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (hRec:∀ r:ℤ_[2],Irreducible (Polynomial.X^3-C (-(((r:ℚ_[2])^3+1)/4)))→(¬∃ j:ℚ_[2],j^2= -(r:ℚ_[2]))→CardTwo (-(((r:ℚ_[2])^3+1)/4)) (r:ℚ_[2])):
    ∃ w:Six d (U*V),w*star w=beta d (U*V) (c*V) Z:=by
  apply both_orders d U V c Z X Y hU hV hD hZ hC
  rw [hc]
  intro r z h k hr hz H
  exact padic2_normalized_seed r z h k hr hz H (hRec r)

theorem actual_padic3 [Fact (Nat.Prime 3)] (d U V c Z X Y:ℚ_[3])
    (hU:U≠0)(hV:V≠0)(hD:4*d= -(U^3+V^3))(hZ:d≠Z^3)(hc:c= -4/3)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (hRec:∀ r:ℤ_[3],Irreducible (Polynomial.X^3-C (-(((r:ℚ_[3])^3+1)/4)))→(¬∃ j:ℚ_[3],j^2= -(r:ℚ_[3]))→CardTwo (-(((r:ℚ_[3])^3+1)/4)) (r:ℚ_[3])):
    ∃ w:Six d (U*V),w*star w=beta d (U*V) (c*V) Z:=by
  apply both_orders d U V c Z X Y hU hV hD hZ hC
  rw [hc]
  intro r z h k hr hz H
  have h4:(4:ZMod 3)≠0:=by change ¬((4:ℕ):ZMod 3)=0;rw [ZMod.natCast_eq_zero_iff];decide
  have hu4:IsUnit (4:ℤ_[3]):=unit_of_residue_ne_zero _ (by rw [map_ofNat];exact h4)
  let d0:=divUnit (-(r^3+1)) 4 hu4
  have hd0:(d0:ℚ_[3])= -(((r:ℚ_[3])^3+1)/4):=by
    change PadicInt.Coe.ringHom d0=_
    unfold d0
    rw [map_divUnit]
    simp only [map_neg,map_add,map_pow,map_one,map_ofNat]
    rw [neg_div];rfl
  have hD0:4*d0+r^3+1=0:=by
    apply Subtype.coe_injective
    change (4:ℚ_[3])*(d0:ℚ_[3])+(r:ℚ_[3])^3+1=0
    rw [hd0];ring
  rw [←hd0] at hz H ⊢
  exact padic3_normalized_seed r d0 (-4/3) z h k hr hD0 (by norm_num) hz H (by rw [hd0]; exact hRec r)
#print axioms actual_padic2
#print axioms actual_padic3
end D5ActualSmallPrimes
