import D6WeightedClear
set_option linter.all false
namespace AtlasD6WeightedLabelClear
open Polynomial Matrix D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6PhysicalActualELiteral D6PhysicalProjectionCenters D6LiteralAdjMV D6LiteralTapes
open AtlasD6WeightedUpper AtlasD6PhaseUpper AtlasD6GenericLabelProjection AtlasD6GenericLabelZEZ AtlasD6GenericLabelYE
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
attribute [local irreducible] lateDD label_lateY label_lateE weightPhysicalSameChartUpper tag1Normal weightedClear
set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem weighted_label_clear_from_fold_residual (sg:Bool)(k:Nat) (n:Nat)(hn0:9≤n)(φ:A→+*K)(hi:Function.Injective φ)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)
 (q:A)(G:Fin 10→PT)(negate:Bool)(a:Fin (n+1)→PT)(b:Fin (n-1)→PT)(c:Fin (n-3)→PT)
 (h215:d 215=raw 215*(lead215 G).num+raw 216*q)
 (h217:d 217=raw 217+raw 218*q)
 (h228:d 228=raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d raw q G))) (List.ofFn (label_R n d a b c))).1.num+raw 229*q)
 (h230:d 230=raw 230+raw 231*q)
 (h241:d 241=raw 241+raw 242*q)(h252:d 252=raw 252+raw 253*q)
 (h274:d 274=ctrEta raw+ctrXi raw*q)
 {l m:Nat}(H:Fin l→PT)(err:Fin m→PT)
 (hN:GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)=
      pol φ d H*pol φ d G+C (φ q)*pol φ d err):
 let D:=lateDD d raw q G negate
 let Y:=label_lateY n d raw q G negate a b c
 let E:=label_lateE n d raw q G negate a b c H err
 let hD:=(late_divisor_specs φ d raw q G negate D (by simp [D]))
 let P:=weightPhysicalSameChartUpper negate sg k φ d raw hd q D Y E hD.1 hD.2.1
 let o:=tag1Normal raw (weightedClear d (readUnaltered P.N) (readUnaltered P.H) (readUnaltered P.S) (readUnaltered P.Z) (readUnaltered P.E) (k+1))
 o.1=P.N.num^(k+1) ∧ 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2:=by
  have hz:=label_Z_EZ_identity n hn0 φ d raw hd q G a b c h215 h217 h228 h230 H err hN
  have hy:=label_scaled_Y_E_identity n φ d raw hd q G negate a b c h215 h241 h252 H err hz
  let D:=lateDD d raw q G negate
  let Y:=label_lateY n d raw q G negate a b c
  let E:=label_lateE n d raw q G negate a b c H err
  have hD:=late_divisor_specs φ d raw q G negate D (by simp [D])
  have hp:GammaActualLowerTerminal.Pe (intPhase negate:K)=GammaActualUpperPE.Pe (intPhase negate:K):=by
    simp [GammaActualLowerTerminal.Pe,GammaActualUpperPE.Pe,map_mul,map_pow,C_ofNat]
  have hy2:((bankPoly φ d Y)^3-GammaActualUpperPE.Pe (intPhase negate:K))%ₘ(bankPoly φ d D)=C (φ q)*bankPoly φ d E:=by
    change ((pol φ d (label_lateY n d raw q G negate a b c))^3-GammaActualUpperPE.Pe (intPhase negate:K))%ₘ(pol φ d (lateDD d raw q G negate))=C (φ q)*pol φ d (label_lateE n d raw q G negate a b c H err)
    rw [←hp]
    exact hy
  exact weightedUpperClearSameChart negate sg k φ hi d raw hd q D Y E hD.1 hD.2.1 h274 hy2
#print axioms weighted_label_clear_from_fold_residual
end AtlasD6WeightedLabelClear