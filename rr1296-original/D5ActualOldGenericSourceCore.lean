import D5GenericRegression7Complete
import D5PinnedAllGroupsCore
namespace D5ActualOldGenericSourceCore
open D5PinnedSourceBindingCore D5GenericFixedCore D5GenericSourceCore D5GenericRegression7Complete
set_option maxRecDepth 60000
set_option maxHeartbeats 7000000
theorem allRaw_eq_plus (k:Fin 1296)(r j h:Nat)
 (hg:(fdesc k r).1≠2 ∧ (fdesc k r).1≠3 ∧ (fdesc k r).1≠6 ∧ (fdesc k r).1≠7):
 D5PinnedAllGroupsCore.srcRaw k r j h=D5PinnedSelectedBindingCore.srcRaw k r j h := by
 unfold D5PinnedAllGroupsCore.srcRaw D5PinnedAllGroupsCore.srcNum D5PinnedAllGroupsCore.srcDen
 unfold D5PinnedSelectedBindingCore.srcRaw D5PinnedSelectedBindingCore.srcNum D5PinnedSelectedBindingCore.srcDen
 rw [D5PinnedAllGroupsCore.prev_num _ _ _ _ hg,D5PinnedAllGroupsCore.prev_den _ _ hg]
theorem plusRaw_eq_base (k:Fin 1296)(r j h:Nat)
 (hg:(fdesc k r).1=4 ∨ (fdesc k r).1=8):
 D5PinnedSelectedBindingCore.srcRaw k r j h=D5PinnedSourceBindingCore.srcRaw k r j h := by
 unfold D5PinnedSelectedBindingCore.srcRaw D5PinnedSelectedBindingCore.srcNum D5PinnedSelectedBindingCore.srcDen
 unfold D5PinnedSourceBindingCore.srcRaw D5PinnedSourceBindingCore.srcNum D5PinnedSourceBindingCore.srcDen
 rcases hg with H|H <;> simp [D5PinnedSelectedBindingCore.rawNumPlus,D5PinnedSelectedBindingCore.rawDenPlus,H]
#print axioms allRaw_eq_plus
#print axioms plusRaw_eq_base

theorem groups1:(List.range 3).all (fun r=>decide ((fdesc 1 r).1≠2 ∧ (fdesc 1 r).1≠3 ∧ (fdesc 1 r).1≠6 ∧ (fdesc 1 r).1≠7))=true := by decide
theorem group_ok1(r:Nat)(hr:r<3):
 (fdesc 1 r).1≠2 ∧ (fdesc 1 r).1≠3 ∧ (fdesc 1 r).1≠6 ∧ (fdesc 1 r).1≠7 :=
 of_decide_eq_true ((List.all_eq_true.mp groups1) r (List.mem_range.mpr hr))
theorem baseGroups1:(List.range 3).all (fun r=>decide ((fdesc 1 r).1=4 ∨ (fdesc 1 r).1=8))=true := by decide
theorem base_group_ok1(r:Nat)(hr:r<3):
 (fdesc 1 r).1=4 ∨ (fdesc 1 r).1=8 := of_decide_eq_true ((List.all_eq_true.mp baseGroups1) r (List.mem_range.mpr hr))
def src1(r:Fin 3)(j:Fin 27)(h:Fin 6):Rat :=
 D5PinnedAllGroupsCore.srcRaw 1 r.val j.val h.val
theorem raw_eq1(r:Fin 3)(j:Fin 27)(h:Fin 6):
 src1 r j h=rawFin t1 r j h := by
 unfold src1 rawFin raw
 rw [allRaw_eq_plus 1 r.val j.val h.val (group_ok1 r.val r.isLt)]
 rw [plusRaw_eq_base 1 r.val j.val h.val (base_group_ok1 r.val r.isLt)]
 exact D5PinnedSourceBindingCore.srcRaw_eq1 r.val j.val h.val r.isLt j.isLt h.isLt
theorem W_eq1(j:Nat)(hj:j<27):srcW 1 j=t1.w j :=
 D5PinnedSourceBindingCore.srcW_eq1 j hj
theorem actual_kernel1(r:Fin 3)(c:Fin 24)(h:Fin 6):
 kernelSource t1 src1 r c h=0 :=
 kernel_of_binding t1 checked1 src1 raw_eq1 r c h
theorem actual_inverse1(r c:Fin 3)(h:Fin 6):
 inverseSource t1 checked1 src1 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 inverse_of_binding t1 checked1 src1 raw_eq1 r c h
theorem actual_L1(c:Fin 24):mappedLCM t1 (srcW 1) c.val=t1.L c.val :=
 lcm_binding t1 checked1 (srcW 1) W_eq1 c.val c.isLt
theorem actual_T1(j:Fin 27)(c:Fin 24)(h:Fin 6):
 (mappedRatio t1 (srcW 1) j.val c.val h.val*(mappedLCM t1 (srcW 1) c.val:Rat)).num=t1.t j.val c.val h.val :=
 T_binding t1 checked1 (srcW 1) W_eq1 j.val c.val h.val j.isLt c.isLt
#print axioms groups1
#print axioms group_ok1
#print axioms baseGroups1
#print axioms base_group_ok1
#print axioms raw_eq1
#print axioms W_eq1
#print axioms actual_kernel1
#print axioms actual_inverse1
#print axioms actual_L1
#print axioms actual_T1

theorem groups2:(List.range 3).all (fun r=>decide ((fdesc 2 r).1≠2 ∧ (fdesc 2 r).1≠3 ∧ (fdesc 2 r).1≠6 ∧ (fdesc 2 r).1≠7))=true := by decide
theorem group_ok2(r:Nat)(hr:r<3):
 (fdesc 2 r).1≠2 ∧ (fdesc 2 r).1≠3 ∧ (fdesc 2 r).1≠6 ∧ (fdesc 2 r).1≠7 :=
 of_decide_eq_true ((List.all_eq_true.mp groups2) r (List.mem_range.mpr hr))
theorem baseGroups2:(List.range 3).all (fun r=>decide ((fdesc 2 r).1=4 ∨ (fdesc 2 r).1=8))=true := by decide
theorem base_group_ok2(r:Nat)(hr:r<3):
 (fdesc 2 r).1=4 ∨ (fdesc 2 r).1=8 := of_decide_eq_true ((List.all_eq_true.mp baseGroups2) r (List.mem_range.mpr hr))
def src2(r:Fin 3)(j:Fin 27)(h:Fin 6):Rat :=
 D5PinnedAllGroupsCore.srcRaw 2 r.val j.val h.val
theorem raw_eq2(r:Fin 3)(j:Fin 27)(h:Fin 6):
 src2 r j h=rawFin t2 r j h := by
 unfold src2 rawFin raw
 rw [allRaw_eq_plus 2 r.val j.val h.val (group_ok2 r.val r.isLt)]
 rw [plusRaw_eq_base 2 r.val j.val h.val (base_group_ok2 r.val r.isLt)]
 exact D5PinnedSourceBindingCore.srcRaw_eq2 r.val j.val h.val r.isLt j.isLt h.isLt
theorem W_eq2(j:Nat)(hj:j<27):srcW 2 j=t2.w j :=
 D5PinnedSourceBindingCore.srcW_eq2 j hj
theorem actual_kernel2(r:Fin 3)(c:Fin 24)(h:Fin 6):
 kernelSource t2 src2 r c h=0 :=
 kernel_of_binding t2 checked2 src2 raw_eq2 r c h
theorem actual_inverse2(r c:Fin 3)(h:Fin 6):
 inverseSource t2 checked2 src2 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 inverse_of_binding t2 checked2 src2 raw_eq2 r c h
theorem actual_L2(c:Fin 24):mappedLCM t2 (srcW 2) c.val=t2.L c.val :=
 lcm_binding t2 checked2 (srcW 2) W_eq2 c.val c.isLt
theorem actual_T2(j:Fin 27)(c:Fin 24)(h:Fin 6):
 (mappedRatio t2 (srcW 2) j.val c.val h.val*(mappedLCM t2 (srcW 2) c.val:Rat)).num=t2.t j.val c.val h.val :=
 T_binding t2 checked2 (srcW 2) W_eq2 j.val c.val h.val j.isLt c.isLt
#print axioms groups2
#print axioms group_ok2
#print axioms baseGroups2
#print axioms base_group_ok2
#print axioms raw_eq2
#print axioms W_eq2
#print axioms actual_kernel2
#print axioms actual_inverse2
#print axioms actual_L2
#print axioms actual_T2

theorem groups3:(List.range 3).all (fun r=>decide ((fdesc 3 r).1≠2 ∧ (fdesc 3 r).1≠3 ∧ (fdesc 3 r).1≠6 ∧ (fdesc 3 r).1≠7))=true := by decide
theorem group_ok3(r:Nat)(hr:r<3):
 (fdesc 3 r).1≠2 ∧ (fdesc 3 r).1≠3 ∧ (fdesc 3 r).1≠6 ∧ (fdesc 3 r).1≠7 :=
 of_decide_eq_true ((List.all_eq_true.mp groups3) r (List.mem_range.mpr hr))
def src3(r:Fin 3)(j:Fin 27)(h:Fin 6):Rat :=
 D5PinnedAllGroupsCore.srcRaw 3 r.val j.val h.val
theorem raw_eq3(r:Fin 3)(j:Fin 27)(h:Fin 6):
 src3 r j h=rawFin t3 r j h := by
 unfold src3 rawFin raw
 rw [allRaw_eq_plus 3 r.val j.val h.val (group_ok3 r.val r.isLt)]
 exact D5PinnedSelectedBindingCore.srcRaw_eq3 r.val j.val h.val r.isLt j.isLt h.isLt
theorem W_eq3(j:Nat)(hj:j<27):srcW 3 j=t3.w j :=
 D5PinnedSelectedBindingCore.srcW_eq3 j hj
theorem actual_kernel3(r:Fin 3)(c:Fin 24)(h:Fin 6):
 kernelSource t3 src3 r c h=0 :=
 kernel_of_binding t3 checked3 src3 raw_eq3 r c h
theorem actual_inverse3(r c:Fin 3)(h:Fin 6):
 inverseSource t3 checked3 src3 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 inverse_of_binding t3 checked3 src3 raw_eq3 r c h
theorem actual_L3(c:Fin 24):mappedLCM t3 (srcW 3) c.val=t3.L c.val :=
 lcm_binding t3 checked3 (srcW 3) W_eq3 c.val c.isLt
theorem actual_T3(j:Fin 27)(c:Fin 24)(h:Fin 6):
 (mappedRatio t3 (srcW 3) j.val c.val h.val*(mappedLCM t3 (srcW 3) c.val:Rat)).num=t3.t j.val c.val h.val :=
 T_binding t3 checked3 (srcW 3) W_eq3 j.val c.val h.val j.isLt c.isLt
#print axioms groups3
#print axioms group_ok3
#print axioms raw_eq3
#print axioms W_eq3
#print axioms actual_kernel3
#print axioms actual_inverse3
#print axioms actual_L3
#print axioms actual_T3

theorem groups4:(List.range 3).all (fun r=>decide ((fdesc 4 r).1≠2 ∧ (fdesc 4 r).1≠3 ∧ (fdesc 4 r).1≠6 ∧ (fdesc 4 r).1≠7))=true := by decide
theorem group_ok4(r:Nat)(hr:r<3):
 (fdesc 4 r).1≠2 ∧ (fdesc 4 r).1≠3 ∧ (fdesc 4 r).1≠6 ∧ (fdesc 4 r).1≠7 :=
 of_decide_eq_true ((List.all_eq_true.mp groups4) r (List.mem_range.mpr hr))
def src4(r:Fin 3)(j:Fin 27)(h:Fin 6):Rat :=
 D5PinnedAllGroupsCore.srcRaw 4 r.val j.val h.val
theorem raw_eq4(r:Fin 3)(j:Fin 27)(h:Fin 6):
 src4 r j h=rawFin t4 r j h := by
 unfold src4 rawFin raw
 rw [allRaw_eq_plus 4 r.val j.val h.val (group_ok4 r.val r.isLt)]
 exact D5PinnedSelectedBindingCore.srcRaw_eq4 r.val j.val h.val r.isLt j.isLt h.isLt
theorem W_eq4(j:Nat)(hj:j<27):srcW 4 j=t4.w j :=
 D5PinnedSelectedBindingCore.srcW_eq4 j hj
theorem actual_kernel4(r:Fin 3)(c:Fin 24)(h:Fin 6):
 kernelSource t4 src4 r c h=0 :=
 kernel_of_binding t4 checked4 src4 raw_eq4 r c h
theorem actual_inverse4(r c:Fin 3)(h:Fin 6):
 inverseSource t4 checked4 src4 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 inverse_of_binding t4 checked4 src4 raw_eq4 r c h
theorem actual_L4(c:Fin 24):mappedLCM t4 (srcW 4) c.val=t4.L c.val :=
 lcm_binding t4 checked4 (srcW 4) W_eq4 c.val c.isLt
theorem actual_T4(j:Fin 27)(c:Fin 24)(h:Fin 6):
 (mappedRatio t4 (srcW 4) j.val c.val h.val*(mappedLCM t4 (srcW 4) c.val:Rat)).num=t4.t j.val c.val h.val :=
 T_binding t4 checked4 (srcW 4) W_eq4 j.val c.val h.val j.isLt c.isLt
#print axioms groups4
#print axioms group_ok4
#print axioms raw_eq4
#print axioms W_eq4
#print axioms actual_kernel4
#print axioms actual_inverse4
#print axioms actual_L4
#print axioms actual_T4

theorem groups5:(List.range 6).all (fun r=>decide ((fdesc 5 r).1≠2 ∧ (fdesc 5 r).1≠3 ∧ (fdesc 5 r).1≠6 ∧ (fdesc 5 r).1≠7))=true := by decide
theorem group_ok5(r:Nat)(hr:r<6):
 (fdesc 5 r).1≠2 ∧ (fdesc 5 r).1≠3 ∧ (fdesc 5 r).1≠6 ∧ (fdesc 5 r).1≠7 :=
 of_decide_eq_true ((List.all_eq_true.mp groups5) r (List.mem_range.mpr hr))
def src5(r:Fin 6)(j:Fin 30)(h:Fin 6):Rat :=
 D5PinnedAllGroupsCore.srcRaw 5 r.val j.val h.val
theorem raw_eq5(r:Fin 6)(j:Fin 30)(h:Fin 6):
 src5 r j h=rawFin t5 r j h := by
 unfold src5 rawFin raw
 rw [allRaw_eq_plus 5 r.val j.val h.val (group_ok5 r.val r.isLt)]
 exact D5PinnedSelectedBindingCore.srcRaw_eq5 r.val j.val h.val r.isLt j.isLt h.isLt
theorem W_eq5(j:Nat)(hj:j<30):srcW 5 j=t5.w j :=
 D5PinnedSelectedBindingCore.srcW_eq5 j hj
theorem actual_kernel5(r:Fin 6)(c:Fin 24)(h:Fin 6):
 kernelSource t5 src5 r c h=0 :=
 kernel_of_binding t5 checked5 src5 raw_eq5 r c h
theorem actual_inverse5(r c:Fin 6)(h:Fin 6):
 inverseSource t5 checked5 src5 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 inverse_of_binding t5 checked5 src5 raw_eq5 r c h
theorem actual_L5(c:Fin 24):mappedLCM t5 (srcW 5) c.val=t5.L c.val :=
 lcm_binding t5 checked5 (srcW 5) W_eq5 c.val c.isLt
theorem actual_T5(j:Fin 30)(c:Fin 24)(h:Fin 6):
 (mappedRatio t5 (srcW 5) j.val c.val h.val*(mappedLCM t5 (srcW 5) c.val:Rat)).num=t5.t j.val c.val h.val :=
 T_binding t5 checked5 (srcW 5) W_eq5 j.val c.val h.val j.isLt c.isLt
#print axioms groups5
#print axioms group_ok5
#print axioms raw_eq5
#print axioms W_eq5
#print axioms actual_kernel5
#print axioms actual_inverse5
#print axioms actual_L5
#print axioms actual_T5

theorem groups81:(List.range 3).all (fun r=>decide ((fdesc 81 r).1≠2 ∧ (fdesc 81 r).1≠3 ∧ (fdesc 81 r).1≠6 ∧ (fdesc 81 r).1≠7))=true := by decide
theorem group_ok81(r:Nat)(hr:r<3):
 (fdesc 81 r).1≠2 ∧ (fdesc 81 r).1≠3 ∧ (fdesc 81 r).1≠6 ∧ (fdesc 81 r).1≠7 :=
 of_decide_eq_true ((List.all_eq_true.mp groups81) r (List.mem_range.mpr hr))
def src81(r:Fin 3)(j:Fin 27)(h:Fin 6):Rat :=
 D5PinnedAllGroupsCore.srcRaw 81 r.val j.val h.val
theorem raw_eq81(r:Fin 3)(j:Fin 27)(h:Fin 6):
 src81 r j h=rawFin t81 r j h := by
 unfold src81 rawFin raw
 rw [allRaw_eq_plus 81 r.val j.val h.val (group_ok81 r.val r.isLt)]
 exact D5PinnedSelectedBindingCore.srcRaw_eq81 r.val j.val h.val r.isLt j.isLt h.isLt
theorem W_eq81(j:Nat)(hj:j<27):srcW 81 j=t81.w j :=
 D5PinnedSelectedBindingCore.srcW_eq81 j hj
theorem actual_kernel81(r:Fin 3)(c:Fin 24)(h:Fin 6):
 kernelSource t81 src81 r c h=0 :=
 kernel_of_binding t81 checked81 src81 raw_eq81 r c h
theorem actual_inverse81(r c:Fin 3)(h:Fin 6):
 inverseSource t81 checked81 src81 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 inverse_of_binding t81 checked81 src81 raw_eq81 r c h
theorem actual_L81(c:Fin 24):mappedLCM t81 (srcW 81) c.val=t81.L c.val :=
 lcm_binding t81 checked81 (srcW 81) W_eq81 c.val c.isLt
theorem actual_T81(j:Fin 27)(c:Fin 24)(h:Fin 6):
 (mappedRatio t81 (srcW 81) j.val c.val h.val*(mappedLCM t81 (srcW 81) c.val:Rat)).num=t81.t j.val c.val h.val :=
 T_binding t81 checked81 (srcW 81) W_eq81 j.val c.val h.val j.isLt c.isLt
#print axioms groups81
#print axioms group_ok81
#print axioms raw_eq81
#print axioms W_eq81
#print axioms actual_kernel81
#print axioms actual_inverse81
#print axioms actual_L81
#print axioms actual_T81

theorem groups162:(List.range 3).all (fun r=>decide ((fdesc 162 r).1≠2 ∧ (fdesc 162 r).1≠3 ∧ (fdesc 162 r).1≠6 ∧ (fdesc 162 r).1≠7))=true := by decide
theorem group_ok162(r:Nat)(hr:r<3):
 (fdesc 162 r).1≠2 ∧ (fdesc 162 r).1≠3 ∧ (fdesc 162 r).1≠6 ∧ (fdesc 162 r).1≠7 :=
 of_decide_eq_true ((List.all_eq_true.mp groups162) r (List.mem_range.mpr hr))
def src162(r:Fin 3)(j:Fin 27)(h:Fin 6):Rat :=
 D5PinnedAllGroupsCore.srcRaw 162 r.val j.val h.val
theorem raw_eq162(r:Fin 3)(j:Fin 27)(h:Fin 6):
 src162 r j h=rawFin t162 r j h := by
 unfold src162 rawFin raw
 rw [allRaw_eq_plus 162 r.val j.val h.val (group_ok162 r.val r.isLt)]
 exact D5PinnedSelectedBindingCore.srcRaw_eq162 r.val j.val h.val r.isLt j.isLt h.isLt
theorem W_eq162(j:Nat)(hj:j<27):srcW 162 j=t162.w j :=
 D5PinnedSelectedBindingCore.srcW_eq162 j hj
theorem actual_kernel162(r:Fin 3)(c:Fin 24)(h:Fin 6):
 kernelSource t162 src162 r c h=0 :=
 kernel_of_binding t162 checked162 src162 raw_eq162 r c h
theorem actual_inverse162(r c:Fin 3)(h:Fin 6):
 inverseSource t162 checked162 src162 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 inverse_of_binding t162 checked162 src162 raw_eq162 r c h
theorem actual_L162(c:Fin 24):mappedLCM t162 (srcW 162) c.val=t162.L c.val :=
 lcm_binding t162 checked162 (srcW 162) W_eq162 c.val c.isLt
theorem actual_T162(j:Fin 27)(c:Fin 24)(h:Fin 6):
 (mappedRatio t162 (srcW 162) j.val c.val h.val*(mappedLCM t162 (srcW 162) c.val:Rat)).num=t162.t j.val c.val h.val :=
 T_binding t162 checked162 (srcW 162) W_eq162 j.val c.val h.val j.isLt c.isLt
#print axioms groups162
#print axioms group_ok162
#print axioms raw_eq162
#print axioms W_eq162
#print axioms actual_kernel162
#print axioms actual_inverse162
#print axioms actual_L162
#print axioms actual_T162
end D5ActualOldGenericSourceCore
