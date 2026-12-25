import D5PinnedAllGroupsCore
import D5GenericLabel27
namespace D5ActualGenericSource27
open D5PinnedSourceBindingCore D5PinnedAllGroupsCore D5GenericFixedCore D5GenericSourceCore
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

theorem actual_shape: pinnedN (labelLinear 27)=11 ∧ fixedDescriptors (labelLinear 27)=[(7,0),(7,1),(7,2),(7,3),(8,0),(8,1)] ∧
 (pinnedMonomials (pinnedN (labelLinear 27))).length=30 := by decide
theorem actual_num:(List.range 6).all (fun r=>(List.range 30).all fun j=>(List.range 6).all fun h=>
 D5PinnedAllGroupsCore.srcNum 27 r j h==(D5GenericLabel27.table).f r j h)=true := by decide
theorem actual_den:(List.range 6).all (fun r=>D5PinnedAllGroupsCore.srcDen 27 r==(D5GenericLabel27.table).den r)=true := by decide
theorem actual_W:(List.range 30).all (fun j=>srcW 27 j==(D5GenericLabel27.table).w j)=true := by decide
theorem num_eq (r j h:Nat)(hr:r<6)(hj:j<30)(hh:h<6):
 D5PinnedAllGroupsCore.srcNum 27 r j h=(D5GenericLabel27.table).f r j h := by
 have A:=(List.all_eq_true.mp actual_num) r (List.mem_range.mpr hr)
 have B:=(List.all_eq_true.mp A) j (List.mem_range.mpr hj)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa only [beq_iff_eq] using C
theorem den_eq (r:Nat)(hr:r<6):
 D5PinnedAllGroupsCore.srcDen 27 r=(D5GenericLabel27.table).den r := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_den) r (List.mem_range.mpr hr)
theorem W_eq (j:Nat)(hj:j<30):srcW 27 j=(D5GenericLabel27.table).w j := by
 simpa only [beq_iff_eq] using (List.all_eq_true.mp actual_W) j (List.mem_range.mpr hj)
def source (r:Fin 6)(j:Fin 30)(h:Fin 6):Rat :=
 D5PinnedAllGroupsCore.srcRaw 27 r.val j.val h.val
theorem source_binding (r:Fin 6)(j:Fin 30)(h:Fin 6):
 source r j h=rawFin D5GenericLabel27.table r j h := by
 unfold source D5PinnedAllGroupsCore.srcRaw rawFin raw
 rw [num_eq r.val j.val h.val r.isLt j.isLt h.isLt,den_eq r.val r.isLt]
theorem actual_kernel (r:Fin 6)(c:Fin 24)(h:Fin 6):
 kernelSource D5GenericLabel27.table source r c h=0 :=
 kernel_of_binding D5GenericLabel27.table D5GenericLabel27.checked source source_binding r c h
theorem actual_inverse (r c:Fin 6)(h:Fin 6):
 inverseSource D5GenericLabel27.table D5GenericLabel27.checked source r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 inverse_of_binding D5GenericLabel27.table D5GenericLabel27.checked source source_binding r c h
theorem actual_lcm (c:Fin 24):
 mappedLCM D5GenericLabel27.table (srcW 27) c.val=(D5GenericLabel27.table).L c.val :=
 lcm_binding D5GenericLabel27.table D5GenericLabel27.checked (srcW 27) W_eq c.val c.isLt
theorem actual_T (j:Fin 30)(c:Fin 24)(h:Fin 6):
 (mappedRatio D5GenericLabel27.table (srcW 27) j.val c.val h.val*(mappedLCM D5GenericLabel27.table (srcW 27) c.val:Rat)).num=(D5GenericLabel27.table).t j.val c.val h.val :=
 T_binding D5GenericLabel27.table D5GenericLabel27.checked (srcW 27) W_eq j.val c.val h.val j.isLt c.isLt
#print axioms actual_shape
#print axioms actual_num
#print axioms actual_den
#print axioms actual_W
#print axioms num_eq
#print axioms den_eq
#print axioms W_eq
#print axioms source_binding
#print axioms actual_kernel
#print axioms actual_inverse
#print axioms actual_lcm
#print axioms actual_T
end D5ActualGenericSource27
