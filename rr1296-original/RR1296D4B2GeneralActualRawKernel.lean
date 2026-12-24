import D6SourceGeneralVmat
import RR1296D4B2ActualEarlyRawLocality
import RR1296D4B2GeneralGeometryKernelLifts
namespace RR1296D4B2GeneralActualRawKernel
open Matrix D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6FormalActualPorts D6Tag1ActualUpperPorts D6ActualVmat D6ActualProjectedTagOne AtlasD6SourceCell RR1296D4B2ActualEarlyRawLocality RR1296D4B2GeneralPhysicalKernelCenter RR1296D4B2GeneralGeometryKernelLifts
set_option maxHeartbeats 1200000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
noncomputable def generalActualV (r:Nat)(B:LabelBasis r)(raw:Fin 364→ℤ)(q:ℤ)(P:FourLowerPorts ℤ)(u i:PortInt):Matrix (Fin 18) (Fin 24) PortInt:=
 sparseProject one (physicalVmatGeneral one r (fourStageD one raw q P) (fourStageZ one raw q P))
 (basisEvalGeneral one r B u i) (basisKeepGeneral r B)
lemma generalActualV_agree175 (r:Nat)(B:LabelBasis r)(raw w:Fin 364→ℤ)(q:ℤ)(P:FourLowerPorts ℤ)(u i:PortInt)
 (h:∀k,k.val<175→w k=raw k):
 generalActualV r B w q P u i=generalActualV r B raw q P u i:=by
 obtain ⟨HD,HZ,HV⟩:=fourStageDZV_agree175 one raw w q P h
 unfold generalActualV;rw [HD,HZ]
lemma general_actual_raw_kernel (p:ℕ)[Fact p.Prime](r:Nat)(B:LabelBasis r)(raw:Fin 364→ℤ)(q:ℤ)(hq:q=p)(P:FourLowerPorts ℤ)(u i:PortInt)
 (C:ColumnLayout)(G:Matrix (Fin 18) (Fin 24) (ZMod p))(a:Fin 24→ZMod p)
 (HV:(generalActualV r B raw q P u i).map (fun b=>(b.num:ZMod p))=G)
 (hdet:(leftGeneral C G).det≠0)(hker:G*ᵥa=0):
 ∃w:Fin 364→ℤ,(∀k,k.val<175→w k=raw k)∧w 181+w 182*q=1∧
 ∀j:Fin 24,((aaGeneral one w q C (generalActualV r B w q P u i) j).num:ZMod p)=a j:=by
 subst q
 obtain ⟨w,hlo,h181,hw⟩:=general_geometry_kernel_reverse p raw C (generalActualV r B raw (p:ℤ) P u i) G a HV hdet hker
 refine ⟨w,hlo,h181,?_⟩
 intro j;rw [generalActualV_agree175 r B raw w (p:ℤ) P u i hlo]
 exact hw j
#print axioms general_actual_raw_kernel
end RR1296D4B2GeneralActualRawKernel


