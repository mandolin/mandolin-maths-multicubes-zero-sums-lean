import D6LabelActualStage
import D6LabelDegree
set_option linter.all false
namespace AtlasD6LabelResidual
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralTapes D6ActualVmat D6LiteralAdjMV
open AtlasD6LabelActualStage AtlasD6LabelPacked AtlasD6LabelRootSupport AtlasD6LabelRootBank AtlasD6LabelRootSame AtlasD6UniversalStart AtlasD6GenericActualStart AtlasD6GenericLabelFold AtlasD6GenericLabelPacks AtlasD6GenericLabelBasis AtlasD6LabelDegree AtlasD6GenericLabelClear
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined
open AtlasD6ActualIntegerAllInputs AtlasD6ActualFibreInputs AtlasD6ActualInitialResidual AtlasD6ActualStartupValues AtlasD6ActualLowerSession AtlasD6ActualLowerBank AtlasD6ActualLowerProduct AtlasD6ActualStartupSession
open AtlasD6PortLocality AtlasD6FourDLocality
variable {K:Type*}[Field K][CharZero K]
local notation "PT" => Port (Fin 364) ℚ
noncomputable section
variable (x:Tag)(B:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(v:Fin 364→ℤ)
def lb0:Fin 364→ℚ:=lsupportBank x (Qstart v) (lroot228 x B (Qstart v) (lroot215 x B (Qstart v) (AtlasD6UniversalBank.late (Qstart v) (fun _=>1))))
def ld:Fin 364→ℚ:=lbank x B (Qstart v)
lemma ld_eq:ld x B v=AtlasD6ActualStartupSession.dbank (lb0 x B v) v:=rfl
lemma hX:∀j,DenSupport Early ((Qstart v).pts.x j):=fun j=>by change DenSupport Early ((P v).x j);rw [px v j];exact den_const _ _
lemma hY:∀j,DenSupport Early ((Qstart v).pts.y j):=fun j=>by change DenSupport Early ((P v).y j);rw [py v j];exact den_const _ _
lemma hZ:∀j,DenSupport Early ((Qstart v).pts.z j):=fun j=>by change DenSupport Early ((P v).z j);rw [pz v j];exact den_const _ _
lemma lr181:ld x B v 181=rawQ v 181+rawQ v 182*q v:=by rw [ld_eq];exact exact181 (base137 (lb0 x B v) v) v
lemma actualLower (φ:ℚ→+*K):FourLowerSession φ (ld x B v) (Qstart v).raw (Qstart v).q (Qstart v).pts:=by
 rw [ld_eq]
 exact actual_sessionK φ (lb0 x B v) v
lemma allSupportRoots (j:Fin 4):
 ld x B v (supportRead j)=(Qstart v).raw (supportRead j)*(lsupport x (Qstart v) j (ld x B v)).num+(Qstart v).raw (supportReadNext j)*(Qstart v).q:=
 ldp_at_support x (Qstart v) (hY v) (hZ v) _ j
lemma stage_res0 (φ:ℚ→+*K)(hd:∀j,φ (ld x B v j)≠0)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (hOld:∀ a b:K,(a=U ∨ a=U*W ∨ a=U*W^2)→(b=I ∨ b= -I)→
 OldRows a b x (labAB x.n) (fixedStart a b (basisData B) (value φ (ld x B v)∘lAA x B (Qstart v) (ld x B v)))):
 D6Tag1PhysicalOrchestration.residual φ (ld x B v) (q v) 
   (GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ (ld x B v) (lA x B (Qstart v) (ld x B v))) (pol φ (ld x B v) (lB x B (Qstart v) (ld x B v))) (pol φ (ld x B v) (lC x B (Qstart v) (ld x B v))))
    (lS0 x B (Qstart v) (ld x B v)):=by
 let d:=ld x B v
 let s:=Qstart v
 have hd0:∀j,φ (AtlasD6ActualStartupSession.dbank (lb0 x B v) v j)≠0:=by rw [←ld_eq];exact hd
 have hE:=actualErrors φ (lb0 x B v) v hd0
 have hU:value φ d (lu s d)^3=2+φ (q v)*value φ d (leu s d):=by simpa only [d,s,lu,leu,Qstart,value_const,←ld_eq x B v] using hE.1
 have hI:value φ d (li s d)^2= -1+φ (q v)*value φ d (lei s d):=by simpa only [d,s,li,lei,Qstart,value_const,←ld_eq x B v] using hE.2
 exact label_stage0_residual x.n B x d φ hd (lu s d) (li s d) (leu s d) (lei s d) (q v) (lAA x B s d) _
    U I W hU hI hu hi hw hw' hOld (label_norm_fits x _)
#print axioms actualLower
#print axioms allSupportRoots
#print axioms stage_res0
end
end AtlasD6LabelResidual