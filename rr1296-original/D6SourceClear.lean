import D6SourceCorrectBanks
import D6WeightedClear
set_option linter.all false
namespace AtlasD6SourceExactAudit
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore AtlasD6WeightedUpper AtlasD6PhaseUpper D6PhysicalActualELiteral Polynomial
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
theorem sourceUpperClearSameChart (negate sg:Bool)(k:Nat)
 (φ:A→+*K)(hi:Function.Injective φ)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)
 (q:A)(D:Fin 10→PT)(Y E:Fin 9→PT)
 (hD:(bankPoly φ d D).Monic)(hD9:(bankPoly φ d D).natDegree=9)
 (h274:d 274=ctrEta raw+ctrXi raw*q)
 (hY:((bankPoly φ d Y)^3-GammaActualUpperPE.Pe (intPhase negate:K))%ₘ(bankPoly φ d D)=C (φ q)*bankPoly φ d E):
 let P:=sourcePhysicalSameChartUpper negate sg k φ d raw hd q D Y E hD hD9
 let o:=tag1Normal raw (weightedClear d (readUnaltered P.N) (readUnaltered P.H)
   (readUnaltered P.S) (readUnaltered P.Z) (readUnaltered P.E) (k+1))
 o.1=P.N.num^(k+1) ∧ 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2:=by
 let P:=sourcePhysicalSameChartUpper negate sg k φ d raw hd q D Y E hD hD9
 have he:(intPhase negate:K)^6=1:=by cases negate <;> norm_num [intPhase]
 have hs:(if sg then (-1:K) else 1)^2=1:=by cases sg <;> norm_num
 have hb:=weighted_certified_same_bank_upper (if sg then (-1:K) else 1) k hs φ d raw hd q
    (intPhase negate:K) he _ _ _ hD hD9 h274 hY
 dsimp only at hb
 rw [←sourcePhysicalSameChartUpper_reads negate sg k φ d raw hd q D Y E hD hD9] at hb
 exact weightedClearNormal φ hi d raw hd _ _ _ _ _ (k+1) hb
#print axioms sourceUpperClearSameChart
end AtlasD6SourceExactAudit
