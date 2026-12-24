import D6SourceZeroTagStartup
import D6SourceGeneralLabelOutput
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank D6FormalActualPorts D6Tag1ActualUpperPorts D6ActualVmat D6Tag1PhysicalOrchestration D6PhysicalActualELiteral D6LiteralTapes D6PhysicalQuotient
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
noncomputable section
def zeroLayout : ColumnLayout := finSumFinEquiv
noncomputable def zeroV (s:Start A)(d:Fin 364→A):Matrix (Fin 18) (Fin 24) PT:=
 physicalVmatGeneral d 6 (fourStageD d s.raw s.q s.pts) (fourStageZ d s.raw s.q s.pts)
def zeroAA (s:Start A)(d:Fin 364→A):Fin 24→PT:=aaGeneral d s.raw s.q zeroLayout (zeroV s d)
def zeroU (s:Start A)(d:Fin 364→A)(j:Fin 4)(k:Fin (width j)):PT:=uLaneGeneral d s.raw s.q zeroLayout (zeroV s d) (row j k)
def zeroFibre (s:Start A)(d:Fin 364→A)(j:Fin 4):RawFibre A (width j-1):=
 let src:=fourStage d s.raw s.q s.pts j
 ⟨src.D,(fun k=>zeroU s d j (Fin.cast (by have:=width_pos_tag1 j;omega) k)),src.z,src.v⟩
def zeroStage0 (s:Start A)(d:Fin 364→A):Stage A 1 28 1:=zeroStartup d (zeroAA s d)
def zeroS1 (s:Start A)(d:Fin 364→A):=physicalFibreGeneral d s.raw 0 (zeroStage0 s d) (zeroA (zeroAA s d)) (zeroB (zeroAA s d)) (zeroC (zeroAA s d)) (zeroFibre s d 0)
def zeroS2 (s:Start A)(d:Fin 364→A):=physicalFibreGeneral d s.raw 1 (zeroS1 s d) (zeroA (zeroAA s d)) (zeroB (zeroAA s d)) (zeroC (zeroAA s d)) (zeroFibre s d 1)
def zeroS3 (s:Start A)(d:Fin 364→A):=physicalFibreGeneral d s.raw 2 (zeroS2 s d) (zeroA (zeroAA s d)) (zeroB (zeroAA s d)) (zeroC (zeroAA s d)) (zeroFibre s d 2)
def zeroFold (s:Start A)(d:Fin 364→A):=physicalFibreGeneral d s.raw 3 (zeroS3 s d) (zeroA (zeroAA s d)) (zeroB (zeroAA s d)) (zeroC (zeroAA s d)) (zeroFibre s d 3)
def zeroFoldG (s:Start A)(d:Fin 364→A):Fin 10→PT:=(zeroFold s d).G
def zeroLateD (s:Start A)(d:Fin 364→A)(p:Bool):=lateDD d s.raw s.q (zeroFoldG s d) p
def zeroLateY (s:Start A)(d:Fin 364→A)(p:Bool):=lateYGeneral d s.raw s.q (zeroFoldG s d) p 6 (zeroA (zeroAA s d)) (zeroB (zeroAA s d)) (zeroC (zeroAA s d))
def zeroLateE (s:Start A)(d:Fin 364→A)(p:Bool):=lateEGeneral d s.raw s.q (zeroFoldG s d) p 6 (zeroA (zeroAA s d)) (zeroB (zeroAA s d)) (zeroC (zeroAA s d)) (zeroFold s d).H (zeroFold s d).err
theorem zeroLayout_left (j:Fin 18):(zeroLayout (Sum.inl j)).val=j.val:=rfl
theorem zeroLayout_right (j:Fin 6):(zeroLayout (Sum.inr j)).val=18+j.val:=rfl
theorem zeroV_mons (j:Fin 24):(generalMon 6 j).1 = if j.val<10 then j.val else if j.val<18 then j.val-10 else j.val-18:=by fin_cases j <;> decide
theorem zeroStageShape (s:Start A)(d:Fin 364→A):
 (zeroStage0 s d).H=(fun _=>pConst 1) ∧ (zeroStage0 s d).G=zeroNorm d (zeroAA s d) ∧ (zeroStage0 s d).err=(fun _=>pConst 0):=⟨rfl,rfl,rfl⟩
#print axioms zeroLayout_left
#print axioms zeroLayout_right
#print axioms zeroV_mons
#print axioms zeroStageShape
end
end AtlasD6SourceLabel