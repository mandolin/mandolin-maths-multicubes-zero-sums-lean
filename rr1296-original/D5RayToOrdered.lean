import D5RayUnitValuation
import D5ActualLocalFivePlus
namespace D5RayToOrdered
open Polynomial D5ResidueCubic D5ActualLocalFivePlus D5RayUnitValuation D5PadicSplitUnits
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]
local notation "bar" => PadicInt.toZMod (p:=p)

def RaySquare (c σ:ZMod p):Prop:=∀ f:Polynomial (ZMod p),
    Irreducible f→f.Monic→f∣cub (-1/4:ZMod p)→
    IsUnit (AdjoinRoot.mk f (C c*(C σ-X)))→
    ∃ a:AdjoinRoot f,IsUnit a∧a^2=AdjoinRoot.mk f (C c*(C σ-X))

/-- Exact normalized test from the actual selected pair, when the
    denominator pair sum is a unit. Only odd ratio valuation triggers
    the ray-square input; no other residue polynomial is substituted. -/
theorem ordered_of_residue (d U V c Z:ZP)(hU:(U:KP)≠0)(hV:IsUnit V)
    (hD:4*d= -(U^3+V^3))(h2:(2:ZMod p)≠0)
    (hSq:bar U=0→RaySquare (bar c) (bar Z/bar V)):
    OrderedTest (d:KP) (U:KP) (V:KP) (c:KP) (Z:KP):=by
  intro r d0 c0 z hr hd hc hz hOdd f hf hm hdiv hBeta
  have hV0:bar V≠0:=isUnit_iff_ne_zero.mp (hV.map bar)
  have hVn:(V:KP)≠0:=isUnit_iff_ne_zero.mp (hV.map (PadicInt.Coe.ringHom (p:=p)))
  have hR:r*V=U:=by
    apply Subtype.coe_injective
    change (r:KP)*(V:KP)=(U:KP)
    rw [hr,div_mul_cancel₀ _ hVn]
  have hZ:z*V=Z:=by
    apply Subtype.coe_injective
    change (z:KP)*(V:KP)=(Z:KP)
    rw [hz,div_mul_cancel₀ _ hVn]
  have hC:c0=c:=Subtype.coe_injective hc
  have hD0:4*d0= -(r^3+1):=by
    apply Subtype.coe_injective
    change 4*(d0:KP)= -((r:KP)^3+1)
    rw [hd,hr]
    have H:=congrArg (PadicInt.Coe.ringHom (p:=p)) hD
    rw [map_mul,map_neg,map_add,map_pow,map_pow,map_ofNat] at H
    change 4*(d:KP)= -((U:KP)^3+(V:KP)^3) at H
    field_simp
    linear_combination H
  have hr0:bar r=0:=by
    by_contra E
    have hu:=unit_of_residue_ne_zero r E
    have H:=unit_valuation_zero (p:=p) hu.unit
    have H':Padic.valuation (r:KP)=0:=by
      rw [show (r:KP)=((hu.unit:ZP):KP) by exact congrArg (fun x:ZP=>(x:KP)) hu.unit_spec.symm]
      exact H
    rw [PadicInt.valuation_coe] at H'
    have HH:r.valuation=0:=by exact_mod_cast H'
    exact hOdd (by rw [HH];decide)
  have hU0:bar U=0:=by rw [←hR,map_mul,hr0,zero_mul]
  have h4:(4:ZMod p)≠0:=by rw [show (4:ZMod p)=(2:ZMod p)^2 by ring];exact pow_ne_zero _ h2
  have hdbar:bar d0= -1/4:=by
    have H:=congrArg bar hD0
    simp only [map_mul,map_neg,map_add,map_pow,map_ofNat,map_one,hr0,zero_pow (by decide:3≠0),zero_add] at H
    apply (eq_div_iff h4).2
    linear_combination H
  have hzbar:bar z=bar Z/bar V:=by
    apply (eq_div_iff hV0).2
    rw [←map_mul,hZ]
  rw [hdbar] at hdiv
  rw [hC,hzbar] at hBeta ⊢
  exact hSq hU0 f hf hm hdiv hBeta
#print axioms ordered_of_residue
end D5RayToOrdered
