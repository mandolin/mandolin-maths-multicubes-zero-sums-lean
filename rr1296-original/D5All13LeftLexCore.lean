import D5GenericSourceLeftCore
import D5GenericLexLinearCore
import D5ExistingTenLayoutsCore
import D5ActualOldGenericSourceCore
import D5ActualGenericSource0
import D5ActualGenericSource648
import D5ActualGenericSource6
import D5ActualGenericSource9
import D5ActualGenericSource27
import D5ActualGenericSource324
namespace D5All13LeftLexCore
open D5GenericFixedCore D5GenericRegression7Complete D5GenericLayoutCore D5GenericLeftInverseCore D5GenericLexLinearCore D5GenericSourceLeftCore
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem left_check0:(List.range 0).all (checkLeftRow D5GenericLabel0.table)=true := by decide
theorem left_rows0(r:Nat)(hr:r<(D5GenericLabel0.table).M):checkLeftRow D5GenericLabel0.table r=true :=
 (List.all_eq_true.mp left_check0) r (List.mem_range.mpr hr)
theorem actual_left0 (r c:Fin ((D5GenericLabel0.table).M))(h:Fin 6):
 leftSource D5GenericLabel0.table D5GenericLabel0.checked D5ActualGenericSource0.source r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 left_of_binding D5GenericLabel0.table D5GenericLabel0.checked left_rows0 D5ActualGenericSource0.source D5ActualGenericSource0.source_binding r c h
theorem actual_lex0(r:Fin ((D5GenericLabel0.table).M))(c:Fin 24)(h:Fin 6):
 ((List.range ((D5GenericLabel0.table).M)).filter (fun p=>decide ((D5GenericLabel0.table).piv p<(D5GenericLabel0.table).kept c.val))).foldl
   (fun a p=>a+colTerm D5GenericLabel0.table r.val c.val h.val ((D5GenericLabel0.table).piv p)) 0+raw D5GenericLabel0.table r.val ((D5GenericLabel0.table).kept c.val) h.val=0 :=
 kept_column_from_earlier D5GenericLabel0.table D5GenericLabel0.checked D5GenericLabel0.actual_layout r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms left_check0
#print axioms left_rows0
#print axioms actual_left0
#print axioms actual_lex0
theorem left_check1:(List.range 3).all (checkLeftRow t1)=true := by decide
theorem left_rows1(r:Nat)(hr:r<(t1).M):checkLeftRow t1 r=true :=
 (List.all_eq_true.mp left_check1) r (List.mem_range.mpr hr)
theorem actual_left1 (r c:Fin ((t1).M))(h:Fin 6):
 leftSource t1 checked1 D5ActualOldGenericSourceCore.src1 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 left_of_binding t1 checked1 left_rows1 D5ActualOldGenericSourceCore.src1 D5ActualOldGenericSourceCore.raw_eq1 r c h
theorem actual_lex1(r:Fin ((t1).M))(c:Fin 24)(h:Fin 6):
 ((List.range ((t1).M)).filter (fun p=>decide ((t1).piv p<(t1).kept c.val))).foldl
   (fun a p=>a+colTerm t1 r.val c.val h.val ((t1).piv p)) 0+raw t1 r.val ((t1).kept c.val) h.val=0 :=
 kept_column_from_earlier t1 checked1 D5ExistingTenLayoutsCore.layout1 r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms left_check1
#print axioms left_rows1
#print axioms actual_left1
#print axioms actual_lex1
theorem left_check2:(List.range 3).all (checkLeftRow t2)=true := by decide
theorem left_rows2(r:Nat)(hr:r<(t2).M):checkLeftRow t2 r=true :=
 (List.all_eq_true.mp left_check2) r (List.mem_range.mpr hr)
theorem actual_left2 (r c:Fin ((t2).M))(h:Fin 6):
 leftSource t2 checked2 D5ActualOldGenericSourceCore.src2 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 left_of_binding t2 checked2 left_rows2 D5ActualOldGenericSourceCore.src2 D5ActualOldGenericSourceCore.raw_eq2 r c h
theorem actual_lex2(r:Fin ((t2).M))(c:Fin 24)(h:Fin 6):
 ((List.range ((t2).M)).filter (fun p=>decide ((t2).piv p<(t2).kept c.val))).foldl
   (fun a p=>a+colTerm t2 r.val c.val h.val ((t2).piv p)) 0+raw t2 r.val ((t2).kept c.val) h.val=0 :=
 kept_column_from_earlier t2 checked2 D5ExistingTenLayoutsCore.layout2 r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms left_check2
#print axioms left_rows2
#print axioms actual_left2
#print axioms actual_lex2
theorem left_check3:(List.range 3).all (checkLeftRow t3)=true := by decide
theorem left_rows3(r:Nat)(hr:r<(t3).M):checkLeftRow t3 r=true :=
 (List.all_eq_true.mp left_check3) r (List.mem_range.mpr hr)
theorem actual_left3 (r c:Fin ((t3).M))(h:Fin 6):
 leftSource t3 checked3 D5ActualOldGenericSourceCore.src3 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 left_of_binding t3 checked3 left_rows3 D5ActualOldGenericSourceCore.src3 D5ActualOldGenericSourceCore.raw_eq3 r c h
theorem actual_lex3(r:Fin ((t3).M))(c:Fin 24)(h:Fin 6):
 ((List.range ((t3).M)).filter (fun p=>decide ((t3).piv p<(t3).kept c.val))).foldl
   (fun a p=>a+colTerm t3 r.val c.val h.val ((t3).piv p)) 0+raw t3 r.val ((t3).kept c.val) h.val=0 :=
 kept_column_from_earlier t3 checked3 D5ExistingTenLayoutsCore.layout3 r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms left_check3
#print axioms left_rows3
#print axioms actual_left3
#print axioms actual_lex3
theorem left_check4:(List.range 3).all (checkLeftRow t4)=true := by decide
theorem left_rows4(r:Nat)(hr:r<(t4).M):checkLeftRow t4 r=true :=
 (List.all_eq_true.mp left_check4) r (List.mem_range.mpr hr)
theorem actual_left4 (r c:Fin ((t4).M))(h:Fin 6):
 leftSource t4 checked4 D5ActualOldGenericSourceCore.src4 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 left_of_binding t4 checked4 left_rows4 D5ActualOldGenericSourceCore.src4 D5ActualOldGenericSourceCore.raw_eq4 r c h
theorem actual_lex4(r:Fin ((t4).M))(c:Fin 24)(h:Fin 6):
 ((List.range ((t4).M)).filter (fun p=>decide ((t4).piv p<(t4).kept c.val))).foldl
   (fun a p=>a+colTerm t4 r.val c.val h.val ((t4).piv p)) 0+raw t4 r.val ((t4).kept c.val) h.val=0 :=
 kept_column_from_earlier t4 checked4 D5ExistingTenLayoutsCore.layout4 r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms left_check4
#print axioms left_rows4
#print axioms actual_left4
#print axioms actual_lex4
theorem left_check5:(List.range 6).all (checkLeftRow t5)=true := by decide
theorem left_rows5(r:Nat)(hr:r<(t5).M):checkLeftRow t5 r=true :=
 (List.all_eq_true.mp left_check5) r (List.mem_range.mpr hr)
theorem actual_left5 (r c:Fin ((t5).M))(h:Fin 6):
 leftSource t5 checked5 D5ActualOldGenericSourceCore.src5 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 left_of_binding t5 checked5 left_rows5 D5ActualOldGenericSourceCore.src5 D5ActualOldGenericSourceCore.raw_eq5 r c h
theorem actual_lex5(r:Fin ((t5).M))(c:Fin 24)(h:Fin 6):
 ((List.range ((t5).M)).filter (fun p=>decide ((t5).piv p<(t5).kept c.val))).foldl
   (fun a p=>a+colTerm t5 r.val c.val h.val ((t5).piv p)) 0+raw t5 r.val ((t5).kept c.val) h.val=0 :=
 kept_column_from_earlier t5 checked5 D5ExistingTenLayoutsCore.layout5 r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms left_check5
#print axioms left_rows5
#print axioms actual_left5
#print axioms actual_lex5
theorem left_check6:(List.range 6).all (checkLeftRow D5GenericLabel6.table)=true := by decide
theorem left_rows6(r:Nat)(hr:r<(D5GenericLabel6.table).M):checkLeftRow D5GenericLabel6.table r=true :=
 (List.all_eq_true.mp left_check6) r (List.mem_range.mpr hr)
theorem actual_left6 (r c:Fin ((D5GenericLabel6.table).M))(h:Fin 6):
 leftSource D5GenericLabel6.table D5GenericLabel6.checked D5ActualGenericSource6.source r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 left_of_binding D5GenericLabel6.table D5GenericLabel6.checked left_rows6 D5ActualGenericSource6.source D5ActualGenericSource6.source_binding r c h
theorem actual_lex6(r:Fin ((D5GenericLabel6.table).M))(c:Fin 24)(h:Fin 6):
 ((List.range ((D5GenericLabel6.table).M)).filter (fun p=>decide ((D5GenericLabel6.table).piv p<(D5GenericLabel6.table).kept c.val))).foldl
   (fun a p=>a+colTerm D5GenericLabel6.table r.val c.val h.val ((D5GenericLabel6.table).piv p)) 0+raw D5GenericLabel6.table r.val ((D5GenericLabel6.table).kept c.val) h.val=0 :=
 kept_column_from_earlier D5GenericLabel6.table D5GenericLabel6.checked D5GenericLabel6.actual_layout r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms left_check6
#print axioms left_rows6
#print axioms actual_left6
#print axioms actual_lex6
theorem left_check9:(List.range 6).all (checkLeftRow D5GenericLabel9.table)=true := by decide
theorem left_rows9(r:Nat)(hr:r<(D5GenericLabel9.table).M):checkLeftRow D5GenericLabel9.table r=true :=
 (List.all_eq_true.mp left_check9) r (List.mem_range.mpr hr)
theorem actual_left9 (r c:Fin ((D5GenericLabel9.table).M))(h:Fin 6):
 leftSource D5GenericLabel9.table D5GenericLabel9.checked D5ActualGenericSource9.source r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 left_of_binding D5GenericLabel9.table D5GenericLabel9.checked left_rows9 D5ActualGenericSource9.source D5ActualGenericSource9.source_binding r c h
theorem actual_lex9(r:Fin ((D5GenericLabel9.table).M))(c:Fin 24)(h:Fin 6):
 ((List.range ((D5GenericLabel9.table).M)).filter (fun p=>decide ((D5GenericLabel9.table).piv p<(D5GenericLabel9.table).kept c.val))).foldl
   (fun a p=>a+colTerm D5GenericLabel9.table r.val c.val h.val ((D5GenericLabel9.table).piv p)) 0+raw D5GenericLabel9.table r.val ((D5GenericLabel9.table).kept c.val) h.val=0 :=
 kept_column_from_earlier D5GenericLabel9.table D5GenericLabel9.checked D5ExistingTenLayoutsCore.layout9 r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms left_check9
#print axioms left_rows9
#print axioms actual_left9
#print axioms actual_lex9
theorem left_check27:(List.range 6).all (checkLeftRow D5GenericLabel27.table)=true := by decide
theorem left_rows27(r:Nat)(hr:r<(D5GenericLabel27.table).M):checkLeftRow D5GenericLabel27.table r=true :=
 (List.all_eq_true.mp left_check27) r (List.mem_range.mpr hr)
theorem actual_left27 (r c:Fin ((D5GenericLabel27.table).M))(h:Fin 6):
 leftSource D5GenericLabel27.table D5GenericLabel27.checked D5ActualGenericSource27.source r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 left_of_binding D5GenericLabel27.table D5GenericLabel27.checked left_rows27 D5ActualGenericSource27.source D5ActualGenericSource27.source_binding r c h
theorem actual_lex27(r:Fin ((D5GenericLabel27.table).M))(c:Fin 24)(h:Fin 6):
 ((List.range ((D5GenericLabel27.table).M)).filter (fun p=>decide ((D5GenericLabel27.table).piv p<(D5GenericLabel27.table).kept c.val))).foldl
   (fun a p=>a+colTerm D5GenericLabel27.table r.val c.val h.val ((D5GenericLabel27.table).piv p)) 0+raw D5GenericLabel27.table r.val ((D5GenericLabel27.table).kept c.val) h.val=0 :=
 kept_column_from_earlier D5GenericLabel27.table D5GenericLabel27.checked D5ExistingTenLayoutsCore.layout27 r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms left_check27
#print axioms left_rows27
#print axioms actual_left27
#print axioms actual_lex27
theorem left_check81:(List.range 3).all (checkLeftRow t81)=true := by decide
theorem left_rows81(r:Nat)(hr:r<(t81).M):checkLeftRow t81 r=true :=
 (List.all_eq_true.mp left_check81) r (List.mem_range.mpr hr)
theorem actual_left81 (r c:Fin ((t81).M))(h:Fin 6):
 leftSource t81 checked81 D5ActualOldGenericSourceCore.src81 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 left_of_binding t81 checked81 left_rows81 D5ActualOldGenericSourceCore.src81 D5ActualOldGenericSourceCore.raw_eq81 r c h
theorem actual_lex81(r:Fin ((t81).M))(c:Fin 24)(h:Fin 6):
 ((List.range ((t81).M)).filter (fun p=>decide ((t81).piv p<(t81).kept c.val))).foldl
   (fun a p=>a+colTerm t81 r.val c.val h.val ((t81).piv p)) 0+raw t81 r.val ((t81).kept c.val) h.val=0 :=
 kept_column_from_earlier t81 checked81 D5ExistingTenLayoutsCore.layout81 r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms left_check81
#print axioms left_rows81
#print axioms actual_left81
#print axioms actual_lex81
theorem left_check162:(List.range 3).all (checkLeftRow t162)=true := by decide
theorem left_rows162(r:Nat)(hr:r<(t162).M):checkLeftRow t162 r=true :=
 (List.all_eq_true.mp left_check162) r (List.mem_range.mpr hr)
theorem actual_left162 (r c:Fin ((t162).M))(h:Fin 6):
 leftSource t162 checked162 D5ActualOldGenericSourceCore.src162 r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 left_of_binding t162 checked162 left_rows162 D5ActualOldGenericSourceCore.src162 D5ActualOldGenericSourceCore.raw_eq162 r c h
theorem actual_lex162(r:Fin ((t162).M))(c:Fin 24)(h:Fin 6):
 ((List.range ((t162).M)).filter (fun p=>decide ((t162).piv p<(t162).kept c.val))).foldl
   (fun a p=>a+colTerm t162 r.val c.val h.val ((t162).piv p)) 0+raw t162 r.val ((t162).kept c.val) h.val=0 :=
 kept_column_from_earlier t162 checked162 D5ExistingTenLayoutsCore.layout162 r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms left_check162
#print axioms left_rows162
#print axioms actual_left162
#print axioms actual_lex162
theorem left_check324:(List.range 6).all (checkLeftRow D5GenericLabel324.table)=true := by decide
theorem left_rows324(r:Nat)(hr:r<(D5GenericLabel324.table).M):checkLeftRow D5GenericLabel324.table r=true :=
 (List.all_eq_true.mp left_check324) r (List.mem_range.mpr hr)
theorem actual_left324 (r c:Fin ((D5GenericLabel324.table).M))(h:Fin 6):
 leftSource D5GenericLabel324.table D5GenericLabel324.checked D5ActualGenericSource324.source r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 left_of_binding D5GenericLabel324.table D5GenericLabel324.checked left_rows324 D5ActualGenericSource324.source D5ActualGenericSource324.source_binding r c h
theorem actual_lex324(r:Fin ((D5GenericLabel324.table).M))(c:Fin 24)(h:Fin 6):
 ((List.range ((D5GenericLabel324.table).M)).filter (fun p=>decide ((D5GenericLabel324.table).piv p<(D5GenericLabel324.table).kept c.val))).foldl
   (fun a p=>a+colTerm D5GenericLabel324.table r.val c.val h.val ((D5GenericLabel324.table).piv p)) 0+raw D5GenericLabel324.table r.val ((D5GenericLabel324.table).kept c.val) h.val=0 :=
 kept_column_from_earlier D5GenericLabel324.table D5GenericLabel324.checked D5ExistingTenLayoutsCore.layout324 r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms left_check324
#print axioms left_rows324
#print axioms actual_left324
#print axioms actual_lex324
theorem left_check648:(List.range 6).all (checkLeftRow D5GenericLabel648.table)=true := by decide
theorem left_rows648(r:Nat)(hr:r<(D5GenericLabel648.table).M):checkLeftRow D5GenericLabel648.table r=true :=
 (List.all_eq_true.mp left_check648) r (List.mem_range.mpr hr)
theorem actual_left648 (r c:Fin ((D5GenericLabel648.table).M))(h:Fin 6):
 leftSource D5GenericLabel648.table D5GenericLabel648.checked D5ActualGenericSource648.source r c h=(if r=c ∧ h.val=0 then 1 else 0) :=
 left_of_binding D5GenericLabel648.table D5GenericLabel648.checked left_rows648 D5ActualGenericSource648.source D5ActualGenericSource648.source_binding r c h
theorem actual_lex648(r:Fin ((D5GenericLabel648.table).M))(c:Fin 24)(h:Fin 6):
 ((List.range ((D5GenericLabel648.table).M)).filter (fun p=>decide ((D5GenericLabel648.table).piv p<(D5GenericLabel648.table).kept c.val))).foldl
   (fun a p=>a+colTerm D5GenericLabel648.table r.val c.val h.val ((D5GenericLabel648.table).piv p)) 0+raw D5GenericLabel648.table r.val ((D5GenericLabel648.table).kept c.val) h.val=0 :=
 kept_column_from_earlier D5GenericLabel648.table D5GenericLabel648.checked D5GenericLabel648.actual_layout r.val c.val h.val r.isLt c.isLt h.isLt
#print axioms left_check648
#print axioms left_rows648
#print axioms actual_left648
#print axioms actual_lex648
end D5All13LeftLexCore
