import D5NegativeTraceRatio
namespace D5Padic2K2Negative
open Polynomial QuadraticAlgebra D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge
open D5Padic2TraceField D5NegativeTraceRatio D5NegativeValuation D5ResidueCubic
variable [Fact (Nat.Prime 2)]
local notation "ZP" => ℤ_[2]
local notation "KP" => ℚ_[2]

/-- Two true near-one norms via the trace Hensel lift, not squares. -/
theorem k2_negative_seed (d:ZP)(q:ZPˣ)(r C0 Z h k:KP)
    (hq:4*((q:ZP):KP)=r+1)(hd:PadicInt.toZMod d≠0)
    (hz:Z≠0)(hv:Padic.valuation Z<0)(hH:h^2+r*k^2=C0*(Z^3-(d:KP))):
    ∃ w:Six (d:KP) r,w*star w=beta (d:KP) r C0 Z:=by
  obtain ⟨t,ht,ht0⟩:=reciprocal_small Z hz hv
  let F:=cubicP d
  let B1:Polynomial ZP:=1-C t*X
  let B2:Polynomial ZP:=C (1-d*t^3)
  have hF:F.map PadicInt.toZMod=cub (PadicInt.toZMod d):=by simp [F,cubicP,cub]
  have h3:(3:ZMod 2)≠0:=by change ¬((3:ℕ):ZMod 2)=0;rw [ZMod.natCast_eq_zero_iff];decide
  have Hsep:(F.map PadicInt.toZMod).Separable:=by rw [hF];exact cub_separable _ hd h3
  have hB1:B1.map PadicInt.toZMod=1:=by simp [B1,ht0]
  have hB2:B2.map PadicInt.toZMod=1:=by simp [B2,ht0]
  have H1:IsUnit (AdjoinRoot.mk (F.map PadicInt.toZMod) (B1.map PadicInt.toZMod)):=by rw [hB1,map_one];exact isUnit_one
  have H2:IsUnit (AdjoinRoot.mk (F.map PadicInt.toZMod) (B2.map PadicInt.toZMod)):=by rw [hB2,map_one];exact isUnit_one
  have hm:F.Monic:=monic_X_pow_sub_C _ (by decide)
  have G1:=trace_to_original F B1 q r hq hm Hsep H1
  have G2:=trace_to_original F B2 q r hq hm Hsep H2
  have hFM:F.map PadicInt.Coe.ringHom=cubicP (d:KP):=by simp [F,cubicP] <;> rfl
  rw [hFM] at G1 G2
  simp only [B1,B2,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X,Polynomial.map_one,PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_one] at G1 G2
  obtain ⟨a,b,hab⟩:=G1
  obtain ⟨c,f,hcf⟩:=G2
  let w1:Six (d:KP) r:=⟨a,b⟩
  let w2:Six (d:KP) r:=⟨c,f⟩
  have he1:QuadraticAlgebra.norm w1=1-AdjoinRoot.of _ (t:KP)*AdjoinRoot.root _:=by
    rw [QuadraticAlgebra.norm_def]
    simp only [w1,sub_neg_eq_add,neg_mul,zero_mul,add_zero,mul_assoc,←pow_two]
    rw [hab];simp only [map_sub,map_mul,map_one,AdjoinRoot.mk_C];rfl
  have he2:QuadraticAlgebra.norm w2=AdjoinRoot.of _ (1-(d:KP)*(t:KP)^3):=by
    rw [QuadraticAlgebra.norm_def]
    simp only [w2,sub_neg_eq_add,neg_mul,zero_mul,add_zero,mul_assoc,←pow_two]
    rw [hcf];simp only [AdjoinRoot.mk_C,map_sub,map_mul,map_pow,map_one];rfl
  have Hn:(1-d*t^3:ZP)≠0:=by
    intro E
    have EE:=congrArg (PadicInt.toZMod (p:=2)) E
    simp [ht0] at EE
  have Hn':(1-(d:KP)*(t:KP)^3)≠0:=by
    exact PadicInt.coe_ne_zero.mpr (by simpa only [PadicInt.coe_sub,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_one] using Hn)
  have hu:IsUnit w2:=QuadraticAlgebra.isUnit_iff_norm_isUnit.2 (by rw [he2];exact (isUnit_iff_ne_zero.mpr Hn').map _)
  exact negative_trace_ratio _ _ _ _ _ _ _ ht hH w1 w2 he1 he2 hu
#print axioms k2_negative_seed
end D5Padic2K2Negative
