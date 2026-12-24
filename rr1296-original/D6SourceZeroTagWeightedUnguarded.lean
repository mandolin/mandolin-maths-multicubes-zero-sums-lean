import D6SourceZeroTagWeighted
import D6SourceZeroTagGuard
import D6SourceGeneralLabelWeightedUnguarded
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6DenseSpecialization AtlasD6SourceCell AtlasD6SourceExactAudit AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6Tag1Ungarded AtlasD6ActualLowerSession AtlasD6PolyEmbed364 AtlasD6ActualFinalPoly AtlasD6FinalNormalMap
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalActualELiteral D6Tag1ActualCRT GammaActualAllFixedNat
noncomputable section
variable {K:Type*}[Field K][CharZero K]
theorem zeroSpecialize (p:PP)(H:∀v,q v≠0→(∀j,zeroBank (labelStartQ v) j≠0)→ev v p=0):p=0:=by
 apply guard_grid_zero p zeroGuard zeroGuard_ne_zero
 intro v hv
 exact H v (zeroRoots_of_guard v hv).1 (zeroRoots_of_guard v hv).2
theorem zeroWeightedGuardedDefect (φ:ℚ→+*K)(negate sg:Bool)(k:Nat)(v:Fin 364→ℤ)(hq:q v≠0)(hd:∀j,zdActual v j≠0):
 defect (zeroWeightedOut (labelStartQ v) negate sg k)=0:=by
 have hdk:∀j,φ (zdActual v j)≠0:=fun j=>(map_ne_zero φ).2 (hd j)
 have hy:=zeroActualLower_phase v φ hdk negate
 have h274:zdActual v 274=ctrEta (labelStartQ v).raw+ctrXi (labelStartQ v).raw*(labelStartQ v).q:=(zeroSimpleRoots (labelStartQ v)).2.2.2.2
 exact zeroWeightedOut_guarded_lower φ (labelStartQ v) negate sg k hdk h274 hy
theorem zeroWeightedDefect_poly_zero (φ:ℚ→+*K)(negate sg:Bool)(k:Nat)
 :
 defect (zeroWeightedOut labelStartP negate sg k)=0:=by
 apply zeroSpecialize
 intro v hq hd
 rw [defect_map,zeroWeightedOut_eval]
 exact zeroWeightedGuardedDefect φ negate sg k v hq hd
theorem zeroWeightedAllRaw (φ:ℚ→+*K)(negate sg:Bool)(k:Nat)(v:Fin 364→ℤ)
 :
 let o:=zeroWeightedOut (labelStartQ v) negate sg k
 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2:=by
 have h:=congrArg (ev v) (zeroWeightedDefect_poly_zero φ negate sg k)
 rw [defect_map,zeroWeightedOut_eval,map_zero] at h
 exact sub_eq_zero.mp h
#print axioms zeroWeightedGuardedDefect
#print axioms zeroWeightedAllRaw
end
end AtlasD6SourceLabel
