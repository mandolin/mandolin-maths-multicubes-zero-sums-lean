import D6SourceGeneralLabelFoldResidual
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalActualELiteral D6LiteralTapes D6LiteralAdjMV GammaActualActiveFloor AtlasD6WeightedUpper
noncomputable section
variable {K:Type*}[Field K][CharZero K]
local notation "PT" => Port (Fin 364) ℚ
attribute [local irreducible] GammaActualUpperPE.Pe pol lateZGeneral stageEZGeneral lateDD lateYGeneral lateEGeneral
theorem genericLowerSameBank_phase (φ:ℚ→+*K)(d raw:Fin 364→ℚ)(hd:∀j,φ (d j)≠0)(q:ℚ)(G:Fin 10→PT)(negate:Bool)(r:Nat)(hr:0<r)(hlen:9≤2*r+3)
 (a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT)
 (h215:d 215=raw 215*(lead215 G).num+raw 216*q)(h217:d 217=raw 217+raw 218*q)
 (h228:d 228=raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d raw q G))) (List.ofFn (projectionRGeneral d r a b c))).1.num+raw 229*q)
 (h230:d 230=raw 230+raw 231*q)(h241:d 241=raw 241+raw 242*q)(h252:d 252=raw 252+raw 253*q)
 {l m:Nat}(H:Fin l→PT)(err:Fin m→PT)
 (hn:norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)=pol φ d H*pol φ d G+C (φ q)*pol φ d err):
 ((pol φ d (lateYGeneral d raw q G negate r a b c))^3-GammaActualUpperPE.Pe (intPhase negate:K))%ₘ(pol φ d (lateDD d raw q G negate))=C (φ q)*pol φ d (lateEGeneral d raw q G negate r a b c H err):=by
 have hZ:=actual_Z_EZGeneral_identity φ d raw hd q G r hr hlen a b c h215 h217 h228 h230 H err hn
 have hY:=actual_scaled_Y_EGeneral_identity φ d raw hd q G negate r a b c h215 h241 h252 H err hZ
 have hp:GammaActualLowerTerminal.Pe (intPhase negate:K)=GammaActualUpperPE.Pe (intPhase negate:K):=by
   simp [GammaActualLowerTerminal.Pe,GammaActualUpperPE.Pe,map_mul,map_pow,C_ofNat]
 rw [hp] at hY
 exact hY
#print axioms genericLowerSameBank_phase
end
end AtlasD6SourceCell