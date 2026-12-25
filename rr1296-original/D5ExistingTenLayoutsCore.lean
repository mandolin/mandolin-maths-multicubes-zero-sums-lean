import D5GenericRegression7Complete
import D5GenericLayoutCore
import D5GenericLabel9
import D5GenericLabel27
import D5GenericLabel324
namespace D5ExistingTenLayoutsCore
open D5GenericFixedCore D5GenericLayoutCore D5GenericRegression7Complete
set_option maxRecDepth 80000
set_option maxHeartbeats 15000000

theorem layout1:Layout t1 := ⟨rfl,by decide,by decide,by decide,by decide,by decide⟩
theorem actual_basis1(r c:Fin 24)(h:Fin 6):basis t1 ((t1).kept r.val) c.val h.val=(if r=c ∧ h.val=0 then 1 else 0) :=
 kept_basis t1 checked1 layout1 r c h
theorem actual_cover1(j:Fin ((t1).N)):
 (∃p:Fin ((t1).M),pivFin t1 checked1 p=j) ∨ (∃c:Fin 24,keptFin t1 layout1 c=j) :=
 covers t1 checked1 layout1 j
theorem actual_disjoint1(p:Fin ((t1).M))(c:Fin 24):
 pivFin t1 checked1 p≠keptFin t1 layout1 c :=
 piv_kept_disjoint t1 checked1 layout1 p c
theorem actual_piv_inj1(r s:Fin ((t1).M))(H:pivFin t1 checked1 r=pivFin t1 checked1 s):r=s :=
 piv_inj t1 checked1 r s H
theorem actual_kept_inj1(r s:Fin 24)(H:keptFin t1 layout1 r=keptFin t1 layout1 s):r=s :=
 kept_inj t1 layout1 r s H
theorem actual_tail1(i:Fin 6):(t1).kept (18+i.val)=(t1).N-6+i.val :=
 tail_exact t1 layout1 i
#print axioms layout1
#print axioms actual_basis1
#print axioms actual_cover1
#print axioms actual_disjoint1
#print axioms actual_piv_inj1
#print axioms actual_kept_inj1
#print axioms actual_tail1

theorem layout2:Layout t2 := ⟨rfl,by decide,by decide,by decide,by decide,by decide⟩
theorem actual_basis2(r c:Fin 24)(h:Fin 6):basis t2 ((t2).kept r.val) c.val h.val=(if r=c ∧ h.val=0 then 1 else 0) :=
 kept_basis t2 checked2 layout2 r c h
theorem actual_cover2(j:Fin ((t2).N)):
 (∃p:Fin ((t2).M),pivFin t2 checked2 p=j) ∨ (∃c:Fin 24,keptFin t2 layout2 c=j) :=
 covers t2 checked2 layout2 j
theorem actual_disjoint2(p:Fin ((t2).M))(c:Fin 24):
 pivFin t2 checked2 p≠keptFin t2 layout2 c :=
 piv_kept_disjoint t2 checked2 layout2 p c
theorem actual_piv_inj2(r s:Fin ((t2).M))(H:pivFin t2 checked2 r=pivFin t2 checked2 s):r=s :=
 piv_inj t2 checked2 r s H
theorem actual_kept_inj2(r s:Fin 24)(H:keptFin t2 layout2 r=keptFin t2 layout2 s):r=s :=
 kept_inj t2 layout2 r s H
theorem actual_tail2(i:Fin 6):(t2).kept (18+i.val)=(t2).N-6+i.val :=
 tail_exact t2 layout2 i
#print axioms layout2
#print axioms actual_basis2
#print axioms actual_cover2
#print axioms actual_disjoint2
#print axioms actual_piv_inj2
#print axioms actual_kept_inj2
#print axioms actual_tail2

theorem layout3:Layout t3 := ⟨rfl,by decide,by decide,by decide,by decide,by decide⟩
theorem actual_basis3(r c:Fin 24)(h:Fin 6):basis t3 ((t3).kept r.val) c.val h.val=(if r=c ∧ h.val=0 then 1 else 0) :=
 kept_basis t3 checked3 layout3 r c h
theorem actual_cover3(j:Fin ((t3).N)):
 (∃p:Fin ((t3).M),pivFin t3 checked3 p=j) ∨ (∃c:Fin 24,keptFin t3 layout3 c=j) :=
 covers t3 checked3 layout3 j
theorem actual_disjoint3(p:Fin ((t3).M))(c:Fin 24):
 pivFin t3 checked3 p≠keptFin t3 layout3 c :=
 piv_kept_disjoint t3 checked3 layout3 p c
theorem actual_piv_inj3(r s:Fin ((t3).M))(H:pivFin t3 checked3 r=pivFin t3 checked3 s):r=s :=
 piv_inj t3 checked3 r s H
theorem actual_kept_inj3(r s:Fin 24)(H:keptFin t3 layout3 r=keptFin t3 layout3 s):r=s :=
 kept_inj t3 layout3 r s H
theorem actual_tail3(i:Fin 6):(t3).kept (18+i.val)=(t3).N-6+i.val :=
 tail_exact t3 layout3 i
#print axioms layout3
#print axioms actual_basis3
#print axioms actual_cover3
#print axioms actual_disjoint3
#print axioms actual_piv_inj3
#print axioms actual_kept_inj3
#print axioms actual_tail3

theorem layout4:Layout t4 := ⟨rfl,by decide,by decide,by decide,by decide,by decide⟩
theorem actual_basis4(r c:Fin 24)(h:Fin 6):basis t4 ((t4).kept r.val) c.val h.val=(if r=c ∧ h.val=0 then 1 else 0) :=
 kept_basis t4 checked4 layout4 r c h
theorem actual_cover4(j:Fin ((t4).N)):
 (∃p:Fin ((t4).M),pivFin t4 checked4 p=j) ∨ (∃c:Fin 24,keptFin t4 layout4 c=j) :=
 covers t4 checked4 layout4 j
theorem actual_disjoint4(p:Fin ((t4).M))(c:Fin 24):
 pivFin t4 checked4 p≠keptFin t4 layout4 c :=
 piv_kept_disjoint t4 checked4 layout4 p c
theorem actual_piv_inj4(r s:Fin ((t4).M))(H:pivFin t4 checked4 r=pivFin t4 checked4 s):r=s :=
 piv_inj t4 checked4 r s H
theorem actual_kept_inj4(r s:Fin 24)(H:keptFin t4 layout4 r=keptFin t4 layout4 s):r=s :=
 kept_inj t4 layout4 r s H
theorem actual_tail4(i:Fin 6):(t4).kept (18+i.val)=(t4).N-6+i.val :=
 tail_exact t4 layout4 i
#print axioms layout4
#print axioms actual_basis4
#print axioms actual_cover4
#print axioms actual_disjoint4
#print axioms actual_piv_inj4
#print axioms actual_kept_inj4
#print axioms actual_tail4

theorem layout5:Layout t5 := ⟨rfl,by decide,by decide,by decide,by decide,by decide⟩
theorem actual_basis5(r c:Fin 24)(h:Fin 6):basis t5 ((t5).kept r.val) c.val h.val=(if r=c ∧ h.val=0 then 1 else 0) :=
 kept_basis t5 checked5 layout5 r c h
theorem actual_cover5(j:Fin ((t5).N)):
 (∃p:Fin ((t5).M),pivFin t5 checked5 p=j) ∨ (∃c:Fin 24,keptFin t5 layout5 c=j) :=
 covers t5 checked5 layout5 j
theorem actual_disjoint5(p:Fin ((t5).M))(c:Fin 24):
 pivFin t5 checked5 p≠keptFin t5 layout5 c :=
 piv_kept_disjoint t5 checked5 layout5 p c
theorem actual_piv_inj5(r s:Fin ((t5).M))(H:pivFin t5 checked5 r=pivFin t5 checked5 s):r=s :=
 piv_inj t5 checked5 r s H
theorem actual_kept_inj5(r s:Fin 24)(H:keptFin t5 layout5 r=keptFin t5 layout5 s):r=s :=
 kept_inj t5 layout5 r s H
theorem actual_tail5(i:Fin 6):(t5).kept (18+i.val)=(t5).N-6+i.val :=
 tail_exact t5 layout5 i
#print axioms layout5
#print axioms actual_basis5
#print axioms actual_cover5
#print axioms actual_disjoint5
#print axioms actual_piv_inj5
#print axioms actual_kept_inj5
#print axioms actual_tail5

theorem layout81:Layout t81 := ⟨rfl,by decide,by decide,by decide,by decide,by decide⟩
theorem actual_basis81(r c:Fin 24)(h:Fin 6):basis t81 ((t81).kept r.val) c.val h.val=(if r=c ∧ h.val=0 then 1 else 0) :=
 kept_basis t81 checked81 layout81 r c h
theorem actual_cover81(j:Fin ((t81).N)):
 (∃p:Fin ((t81).M),pivFin t81 checked81 p=j) ∨ (∃c:Fin 24,keptFin t81 layout81 c=j) :=
 covers t81 checked81 layout81 j
theorem actual_disjoint81(p:Fin ((t81).M))(c:Fin 24):
 pivFin t81 checked81 p≠keptFin t81 layout81 c :=
 piv_kept_disjoint t81 checked81 layout81 p c
theorem actual_piv_inj81(r s:Fin ((t81).M))(H:pivFin t81 checked81 r=pivFin t81 checked81 s):r=s :=
 piv_inj t81 checked81 r s H
theorem actual_kept_inj81(r s:Fin 24)(H:keptFin t81 layout81 r=keptFin t81 layout81 s):r=s :=
 kept_inj t81 layout81 r s H
theorem actual_tail81(i:Fin 6):(t81).kept (18+i.val)=(t81).N-6+i.val :=
 tail_exact t81 layout81 i
#print axioms layout81
#print axioms actual_basis81
#print axioms actual_cover81
#print axioms actual_disjoint81
#print axioms actual_piv_inj81
#print axioms actual_kept_inj81
#print axioms actual_tail81

theorem layout162:Layout t162 := ⟨rfl,by decide,by decide,by decide,by decide,by decide⟩
theorem actual_basis162(r c:Fin 24)(h:Fin 6):basis t162 ((t162).kept r.val) c.val h.val=(if r=c ∧ h.val=0 then 1 else 0) :=
 kept_basis t162 checked162 layout162 r c h
theorem actual_cover162(j:Fin ((t162).N)):
 (∃p:Fin ((t162).M),pivFin t162 checked162 p=j) ∨ (∃c:Fin 24,keptFin t162 layout162 c=j) :=
 covers t162 checked162 layout162 j
theorem actual_disjoint162(p:Fin ((t162).M))(c:Fin 24):
 pivFin t162 checked162 p≠keptFin t162 layout162 c :=
 piv_kept_disjoint t162 checked162 layout162 p c
theorem actual_piv_inj162(r s:Fin ((t162).M))(H:pivFin t162 checked162 r=pivFin t162 checked162 s):r=s :=
 piv_inj t162 checked162 r s H
theorem actual_kept_inj162(r s:Fin 24)(H:keptFin t162 layout162 r=keptFin t162 layout162 s):r=s :=
 kept_inj t162 layout162 r s H
theorem actual_tail162(i:Fin 6):(t162).kept (18+i.val)=(t162).N-6+i.val :=
 tail_exact t162 layout162 i
#print axioms layout162
#print axioms actual_basis162
#print axioms actual_cover162
#print axioms actual_disjoint162
#print axioms actual_piv_inj162
#print axioms actual_kept_inj162
#print axioms actual_tail162

theorem layout324:Layout D5GenericLabel324.table := ⟨rfl,by decide,by decide,by decide,by decide,by decide⟩
theorem actual_basis324(r c:Fin 24)(h:Fin 6):basis D5GenericLabel324.table ((D5GenericLabel324.table).kept r.val) c.val h.val=(if r=c ∧ h.val=0 then 1 else 0) :=
 kept_basis D5GenericLabel324.table D5GenericLabel324.checked layout324 r c h
theorem actual_cover324(j:Fin ((D5GenericLabel324.table).N)):
 (∃p:Fin ((D5GenericLabel324.table).M),pivFin D5GenericLabel324.table D5GenericLabel324.checked p=j) ∨ (∃c:Fin 24,keptFin D5GenericLabel324.table layout324 c=j) :=
 covers D5GenericLabel324.table D5GenericLabel324.checked layout324 j
theorem actual_disjoint324(p:Fin ((D5GenericLabel324.table).M))(c:Fin 24):
 pivFin D5GenericLabel324.table D5GenericLabel324.checked p≠keptFin D5GenericLabel324.table layout324 c :=
 piv_kept_disjoint D5GenericLabel324.table D5GenericLabel324.checked layout324 p c
theorem actual_piv_inj324(r s:Fin ((D5GenericLabel324.table).M))(H:pivFin D5GenericLabel324.table D5GenericLabel324.checked r=pivFin D5GenericLabel324.table D5GenericLabel324.checked s):r=s :=
 piv_inj D5GenericLabel324.table D5GenericLabel324.checked r s H
theorem actual_kept_inj324(r s:Fin 24)(H:keptFin D5GenericLabel324.table layout324 r=keptFin D5GenericLabel324.table layout324 s):r=s :=
 kept_inj D5GenericLabel324.table layout324 r s H
theorem actual_tail324(i:Fin 6):(D5GenericLabel324.table).kept (18+i.val)=(D5GenericLabel324.table).N-6+i.val :=
 tail_exact D5GenericLabel324.table layout324 i
#print axioms layout324
#print axioms actual_basis324
#print axioms actual_cover324
#print axioms actual_disjoint324
#print axioms actual_piv_inj324
#print axioms actual_kept_inj324
#print axioms actual_tail324

theorem layout9:Layout D5GenericLabel9.table := ⟨rfl,by decide,by decide,by decide,by decide,by decide⟩
theorem actual_basis9(r c:Fin 24)(h:Fin 6):basis D5GenericLabel9.table ((D5GenericLabel9.table).kept r.val) c.val h.val=(if r=c ∧ h.val=0 then 1 else 0) :=
 kept_basis D5GenericLabel9.table D5GenericLabel9.checked layout9 r c h
theorem actual_cover9(j:Fin ((D5GenericLabel9.table).N)):
 (∃p:Fin ((D5GenericLabel9.table).M),pivFin D5GenericLabel9.table D5GenericLabel9.checked p=j) ∨ (∃c:Fin 24,keptFin D5GenericLabel9.table layout9 c=j) :=
 covers D5GenericLabel9.table D5GenericLabel9.checked layout9 j
theorem actual_disjoint9(p:Fin ((D5GenericLabel9.table).M))(c:Fin 24):
 pivFin D5GenericLabel9.table D5GenericLabel9.checked p≠keptFin D5GenericLabel9.table layout9 c :=
 piv_kept_disjoint D5GenericLabel9.table D5GenericLabel9.checked layout9 p c
theorem actual_piv_inj9(r s:Fin ((D5GenericLabel9.table).M))(H:pivFin D5GenericLabel9.table D5GenericLabel9.checked r=pivFin D5GenericLabel9.table D5GenericLabel9.checked s):r=s :=
 piv_inj D5GenericLabel9.table D5GenericLabel9.checked r s H
theorem actual_kept_inj9(r s:Fin 24)(H:keptFin D5GenericLabel9.table layout9 r=keptFin D5GenericLabel9.table layout9 s):r=s :=
 kept_inj D5GenericLabel9.table layout9 r s H
theorem actual_tail9(i:Fin 6):(D5GenericLabel9.table).kept (18+i.val)=(D5GenericLabel9.table).N-6+i.val :=
 tail_exact D5GenericLabel9.table layout9 i
#print axioms layout9
#print axioms actual_basis9
#print axioms actual_cover9
#print axioms actual_disjoint9
#print axioms actual_piv_inj9
#print axioms actual_kept_inj9
#print axioms actual_tail9

theorem layout27:Layout D5GenericLabel27.table := ⟨rfl,by decide,by decide,by decide,by decide,by decide⟩
theorem actual_basis27(r c:Fin 24)(h:Fin 6):basis D5GenericLabel27.table ((D5GenericLabel27.table).kept r.val) c.val h.val=(if r=c ∧ h.val=0 then 1 else 0) :=
 kept_basis D5GenericLabel27.table D5GenericLabel27.checked layout27 r c h
theorem actual_cover27(j:Fin ((D5GenericLabel27.table).N)):
 (∃p:Fin ((D5GenericLabel27.table).M),pivFin D5GenericLabel27.table D5GenericLabel27.checked p=j) ∨ (∃c:Fin 24,keptFin D5GenericLabel27.table layout27 c=j) :=
 covers D5GenericLabel27.table D5GenericLabel27.checked layout27 j
theorem actual_disjoint27(p:Fin ((D5GenericLabel27.table).M))(c:Fin 24):
 pivFin D5GenericLabel27.table D5GenericLabel27.checked p≠keptFin D5GenericLabel27.table layout27 c :=
 piv_kept_disjoint D5GenericLabel27.table D5GenericLabel27.checked layout27 p c
theorem actual_piv_inj27(r s:Fin ((D5GenericLabel27.table).M))(H:pivFin D5GenericLabel27.table D5GenericLabel27.checked r=pivFin D5GenericLabel27.table D5GenericLabel27.checked s):r=s :=
 piv_inj D5GenericLabel27.table D5GenericLabel27.checked r s H
theorem actual_kept_inj27(r s:Fin 24)(H:keptFin D5GenericLabel27.table layout27 r=keptFin D5GenericLabel27.table layout27 s):r=s :=
 kept_inj D5GenericLabel27.table layout27 r s H
theorem actual_tail27(i:Fin 6):(D5GenericLabel27.table).kept (18+i.val)=(D5GenericLabel27.table).N-6+i.val :=
 tail_exact D5GenericLabel27.table layout27 i
#print axioms layout27
#print axioms actual_basis27
#print axioms actual_cover27
#print axioms actual_disjoint27
#print axioms actual_piv_inj27
#print axioms actual_kept_inj27
#print axioms actual_tail27
end D5ExistingTenLayoutsCore
