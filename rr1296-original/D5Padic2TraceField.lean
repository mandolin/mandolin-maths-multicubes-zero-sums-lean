import D5Padic2TracePoly
namespace D5Padic2TraceField
open Polynomial D5Padic2TracePoly
variable [Fact (Nat.Prime 2)]
local notation "ZP" => ℤ_[2]
local notation "KP" => ℚ_[2]

noncomputable def fieldMap (F:Polynomial ZP):AdjoinRoot F→+*AdjoinRoot (F.map PadicInt.Coe.ringHom):=
  AdjoinRoot.map PadicInt.Coe.ringHom F _ dvd_rfl
theorem fieldMap_mk (F Q:Polynomial ZP):
    fieldMap F (AdjoinRoot.mk F Q)=AdjoinRoot.mk (F.map PadicInt.Coe.ringHom) (Q.map PadicInt.Coe.ringHom):=by
  unfold fieldMap AdjoinRoot.map
  rw [AdjoinRoot.lift_mk,←Polynomial.eval₂_map]
  change (Q.map PadicInt.Coe.ringHom).eval₂ (AdjoinRoot.of _) (AdjoinRoot.root _)=_
  rw [←AdjoinRoot.algebraMap_eq,←aeval_def,AdjoinRoot.aeval_eq]

/-- Convert trace norm to actual original scalar-square norm in any
    Q2 polynomial quotient, with exact q=(1+r)/4. -/
theorem trace_to_original (F B:Polynomial ZP)(q:ZPˣ)(r:KP)(hq:4*((q:ZP):KP)=r+1)
    (hm:F.Monic)(hs:(F.map PadicInt.toZMod).Separable)
    (hB:IsUnit (AdjoinRoot.mk (F.map PadicInt.toZMod) (B.map PadicInt.toZMod))):
    ∃ a b:AdjoinRoot (F.map PadicInt.Coe.ringHom),a^2+AdjoinRoot.of _ r*b^2=
      AdjoinRoot.mk _ (B.map PadicInt.Coe.ringHom):=by
  obtain ⟨a,b,hab⟩:=padic2_trace_poly F B q hm hs hB
  let f:=fieldMap F
  let e:=AdjoinRoot.of (F.map PadicInt.Coe.ringHom)
  have H:=congrArg f hab
  rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,fieldMap_mk] at H
  have E:f (AdjoinRoot.of F (q:ZP))=e ((q:ZP):KP):=by
    change f (AdjoinRoot.mk F (C (q:ZP)))=_
    rw [fieldMap_mk,Polynomial.map_C,AdjoinRoot.mk_C]
    rfl
  rw [E] at H
  have h4:e (4:KP)*e ((q:ZP):KP)=e r+1:=by rw [←map_mul,hq,map_add,map_one]
  have hhalf:e (1/2:KP)*2=1:=by rw [←map_ofNat e 2,←map_mul];norm_num
  let t:=e (1/2:KP)
  refine ⟨f a+t*f b,t*f b,?_⟩
  have Ht:t*2=1:=hhalf
  have H4:4*t^2=1:=by linear_combination (t*2+1)*Ht
  have Hq: t^2*(e r+1)=e ((q:ZP):KP):=by
    rw [←h4,map_ofNat]
    linear_combination e ((q:ZP):KP)*H4
  linear_combination H+(f a*f b)*Ht+(f b)^2*Hq
#print axioms fieldMap_mk
#print axioms trace_to_original
end D5Padic2TraceField

