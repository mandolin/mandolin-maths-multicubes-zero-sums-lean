import D6SourceGeneralVmat
set_option linter.all false
namespace AtlasD6SourceCell
open Matrix D6FormalActualPorts D6Tag1CenteredPhysical D6Tag1RealCenteredKernel
variable {A K:Type*}[CommRing A][Nontrivial A][Field K]
local notation "PT" => Port (Fin 364) A
abbrev ColumnLayout:=Fin 18 ⊕ Fin 6 ≃ Fin 24
def leftGeneral {R:Type*}(C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) R):Matrix (Fin 18) (Fin 18) R:=fun i j=>V i (C (.inl j))
def rightGeneral {R:Type*}(C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) R):Matrix (Fin 18) (Fin 6) R:=fun i j=>V i (C (.inr j))
def viaGeneral {R:Type*}(C:ColumnLayout)(a:Fin 18 ⊕ Fin 6→R):Fin 24→R:=fun j=>a (C.symm j)
theorem column_transport_general (C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) K)(a:Fin 18 ⊕ Fin 6→K)(i:Fin 18):
 (V*ᵥviaGeneral C a) i=(projected (leftGeneral C V) (rightGeneral C V)*ᵥa) i:=by
 classical
 calc
  _=∑j:Fin 18 ⊕ Fin 6,V i (C j)*viaGeneral C a (C j):=by unfold Matrix.mulVec dotProduct;exact (Equiv.sum_comp C (fun j=>V i j*viaGeneral C a j)).symm
  _=_:=by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _
    have hj:viaGeneral C a (C j)=a j:=by simp [viaGeneral]
    rw [hj]
    cases j <;> rfl
noncomputable def kCenterGeneral (d raw:Fin 364→A)(q:A)(C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) PT)(j:Fin 18 ⊕ Fin 6):PT×PT:=
 physCenter d 181 (kernelRawPort d raw (leftGeneral C V) (rightGeneral C V) j) q (raw 181) (raw 182) (raw (reading183 (C j)))
noncomputable def uLaneGeneral (d raw:Fin 364→A)(q:A)(C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) PT)(i:Fin 18):PT:=
 uDot d (V i) (fun j:Fin 24=>(kCenterGeneral d raw q C V (C.symm j)).2)
noncomputable def aaGeneral (d raw:Fin 364→A)(q:A)(C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) PT):Fin 24→PT:=
 viaGeneral C (fun j=>(kCenterGeneral d raw q C V j).1)
theorem kCenterGeneral_value (φ:A→+*K)(d rawIn:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) PT)(h181:d 181=rawIn 181+rawIn 182*q)(j:Fin 18 ⊕ Fin 6):
 value φ d (kCenterGeneral d rawIn q C V j).1=
 raw (leftGeneral C (V.map (value φ d))) (rightGeneral C (V.map (value φ d))) (fun k=>φ (rawIn (reading175 k))) j+
 φ q*value φ d (kCenterGeneral d rawIn q C V j).2:=by
 change value φ d (kCenterGeneral d rawIn q C V j).1=raw ((leftGeneral C V).map (value φ d)) ((rightGeneral C V).map (value φ d)) _ j+_
 rw [←kernelRawPort_value φ d rawIn hd]
 exact physical_session_center φ d hd 181 _ q _ _ _ h181
theorem uLaneGeneral_value (φ:A→+*K)(d rawIn:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) PT)(i:Fin 18):
 value φ d (uLaneGeneral d rawIn q C V i)=(V.map (value φ d)*ᵥviaGeneral C (fun j=>value φ d (kCenterGeneral d rawIn q C V j).2)) i:=by
 rw [uLaneGeneral,uDot_value φ d hd]
 rfl
theorem actual_general_centered_rows (φ:A→+*K)(d rawIn:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(C:ColumnLayout)(V:Matrix (Fin 18) (Fin 24) PT)(h181:d 181=rawIn 181+rawIn 182*q)(i:Fin 18):
 (V.map (value φ d)*ᵥ(value φ d∘aaGeneral d rawIn q C V)) i=φ q*value φ d (uLaneGeneral d rawIn q C V i):=by
 let δ:=fun j=>value φ d (kCenterGeneral d rawIn q C V j).2
 have he:value φ d∘aaGeneral d rawIn q C V=viaGeneral C (fun j=>value φ d (kCenterGeneral d rawIn q C V j).1):=rfl
 rw [he,column_transport_general,uLaneGeneral_value φ d rawIn hd,column_transport_general]
 have hk:(fun j=>value φ d (kCenterGeneral d rawIn q C V j).1)=
 raw (leftGeneral C (V.map (value φ d))) (rightGeneral C (V.map (value φ d))) (fun k=>φ (rawIn (reading175 k)))+φ q•δ:=
 funext (kCenterGeneral_value φ d rawIn hd q C V h181)
 rw [hk,actual_centered_rows]
 rfl
#print axioms kCenterGeneral_value
#print axioms actual_general_centered_rows
end AtlasD6SourceCell
