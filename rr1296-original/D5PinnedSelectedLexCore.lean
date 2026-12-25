import D5PinnedSelectedBindingCore
namespace D5PinnedSelectedLexCore
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def pc3(p:Nat):Nat := D5FullFixedLabel3.get D5FullFixedLabel3.piv p
def kc3(c:Nat):Nat := D5FullFixedLabel3.get D5FullFixedLabel3.kept c
def checkSorted3:Bool :=
 (List.range 3).all fun p=>(List.range 3).all fun q=>
  if p<q then decide (pc3 p<pc3 q) else true
def checkLex3:Bool :=
 (List.range 24).all fun c=>(List.range 3).all fun p=>(List.range 6).all fun h=>
  if kc3 c<pc3 p then D5FullFixedLabel3.t (pc3 p) c h==0 else true
theorem actual_sorted3:checkSorted3=true := by decide
theorem actual_no_later3:checkLex3=true := by decide
theorem sorted3(p q:Nat)(hp:p<3)(hq:q<3)(H:p<q):
 pc3 p<pc3 q := by
 have A:=(List.all_eq_true.mp actual_sorted3) p (List.mem_range.mpr hp)
 have B:=(List.all_eq_true.mp A) q (List.mem_range.mpr hq)
 simpa [H] using B
theorem lex_no_later3(c p h:Nat)(hc:c<24)(hp:p<3)(hh:h<6)(H:kc3 c<pc3 p):
 D5FullFixedLabel3.t (pc3 p) c h=0 := by
 have A:=(List.all_eq_true.mp actual_no_later3) c (List.mem_range.mpr hc)
 have B:=(List.all_eq_true.mp A) p (List.mem_range.mpr hp)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa [H] using C
#print axioms actual_sorted3
#print axioms actual_no_later3
#print axioms sorted3
#print axioms lex_no_later3

def pc4(p:Nat):Nat := D5FullFixedLabel4.get D5FullFixedLabel4.piv p
def kc4(c:Nat):Nat := D5FullFixedLabel4.get D5FullFixedLabel4.kept c
def checkSorted4:Bool :=
 (List.range 3).all fun p=>(List.range 3).all fun q=>
  if p<q then decide (pc4 p<pc4 q) else true
def checkLex4:Bool :=
 (List.range 24).all fun c=>(List.range 3).all fun p=>(List.range 6).all fun h=>
  if kc4 c<pc4 p then D5FullFixedLabel4.t (pc4 p) c h==0 else true
theorem actual_sorted4:checkSorted4=true := by decide
theorem actual_no_later4:checkLex4=true := by decide
theorem sorted4(p q:Nat)(hp:p<3)(hq:q<3)(H:p<q):
 pc4 p<pc4 q := by
 have A:=(List.all_eq_true.mp actual_sorted4) p (List.mem_range.mpr hp)
 have B:=(List.all_eq_true.mp A) q (List.mem_range.mpr hq)
 simpa [H] using B
theorem lex_no_later4(c p h:Nat)(hc:c<24)(hp:p<3)(hh:h<6)(H:kc4 c<pc4 p):
 D5FullFixedLabel4.t (pc4 p) c h=0 := by
 have A:=(List.all_eq_true.mp actual_no_later4) c (List.mem_range.mpr hc)
 have B:=(List.all_eq_true.mp A) p (List.mem_range.mpr hp)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa [H] using C
#print axioms actual_sorted4
#print axioms actual_no_later4
#print axioms sorted4
#print axioms lex_no_later4

def pc5(p:Nat):Nat := D5FullFixedLabel5.get D5FullFixedLabel5.piv p
def kc5(c:Nat):Nat := D5FullFixedLabel5.get D5FullFixedLabel5.kept c
def checkSorted5:Bool :=
 (List.range 6).all fun p=>(List.range 6).all fun q=>
  if p<q then decide (pc5 p<pc5 q) else true
def checkLex5:Bool :=
 (List.range 24).all fun c=>(List.range 6).all fun p=>(List.range 6).all fun h=>
  if kc5 c<pc5 p then D5FullFixedLabel5.t (pc5 p) c h==0 else true
theorem actual_sorted5:checkSorted5=true := by decide
theorem actual_no_later5:checkLex5=true := by decide
theorem sorted5(p q:Nat)(hp:p<6)(hq:q<6)(H:p<q):
 pc5 p<pc5 q := by
 have A:=(List.all_eq_true.mp actual_sorted5) p (List.mem_range.mpr hp)
 have B:=(List.all_eq_true.mp A) q (List.mem_range.mpr hq)
 simpa [H] using B
theorem lex_no_later5(c p h:Nat)(hc:c<24)(hp:p<6)(hh:h<6)(H:kc5 c<pc5 p):
 D5FullFixedLabel5.t (pc5 p) c h=0 := by
 have A:=(List.all_eq_true.mp actual_no_later5) c (List.mem_range.mpr hc)
 have B:=(List.all_eq_true.mp A) p (List.mem_range.mpr hp)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa [H] using C
#print axioms actual_sorted5
#print axioms actual_no_later5
#print axioms sorted5
#print axioms lex_no_later5

def pc81(p:Nat):Nat := D5FullFixedLabel81.get D5FullFixedLabel81.piv p
def kc81(c:Nat):Nat := D5FullFixedLabel81.get D5FullFixedLabel81.kept c
def checkSorted81:Bool :=
 (List.range 3).all fun p=>(List.range 3).all fun q=>
  if p<q then decide (pc81 p<pc81 q) else true
def checkLex81:Bool :=
 (List.range 24).all fun c=>(List.range 3).all fun p=>(List.range 6).all fun h=>
  if kc81 c<pc81 p then D5FullFixedLabel81.t (pc81 p) c h==0 else true
theorem actual_sorted81:checkSorted81=true := by decide
theorem actual_no_later81:checkLex81=true := by decide
theorem sorted81(p q:Nat)(hp:p<3)(hq:q<3)(H:p<q):
 pc81 p<pc81 q := by
 have A:=(List.all_eq_true.mp actual_sorted81) p (List.mem_range.mpr hp)
 have B:=(List.all_eq_true.mp A) q (List.mem_range.mpr hq)
 simpa [H] using B
theorem lex_no_later81(c p h:Nat)(hc:c<24)(hp:p<3)(hh:h<6)(H:kc81 c<pc81 p):
 D5FullFixedLabel81.t (pc81 p) c h=0 := by
 have A:=(List.all_eq_true.mp actual_no_later81) c (List.mem_range.mpr hc)
 have B:=(List.all_eq_true.mp A) p (List.mem_range.mpr hp)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa [H] using C
#print axioms actual_sorted81
#print axioms actual_no_later81
#print axioms sorted81
#print axioms lex_no_later81

def pc162(p:Nat):Nat := D5FullFixedLabel162.get D5FullFixedLabel162.piv p
def kc162(c:Nat):Nat := D5FullFixedLabel162.get D5FullFixedLabel162.kept c
def checkSorted162:Bool :=
 (List.range 3).all fun p=>(List.range 3).all fun q=>
  if p<q then decide (pc162 p<pc162 q) else true
def checkLex162:Bool :=
 (List.range 24).all fun c=>(List.range 3).all fun p=>(List.range 6).all fun h=>
  if kc162 c<pc162 p then D5FullFixedLabel162.t (pc162 p) c h==0 else true
theorem actual_sorted162:checkSorted162=true := by decide
theorem actual_no_later162:checkLex162=true := by decide
theorem sorted162(p q:Nat)(hp:p<3)(hq:q<3)(H:p<q):
 pc162 p<pc162 q := by
 have A:=(List.all_eq_true.mp actual_sorted162) p (List.mem_range.mpr hp)
 have B:=(List.all_eq_true.mp A) q (List.mem_range.mpr hq)
 simpa [H] using B
theorem lex_no_later162(c p h:Nat)(hc:c<24)(hp:p<3)(hh:h<6)(H:kc162 c<pc162 p):
 D5FullFixedLabel162.t (pc162 p) c h=0 := by
 have A:=(List.all_eq_true.mp actual_no_later162) c (List.mem_range.mpr hc)
 have B:=(List.all_eq_true.mp A) p (List.mem_range.mpr hp)
 have C:=(List.all_eq_true.mp B) h (List.mem_range.mpr hh)
 simpa [H] using C
#print axioms actual_sorted162
#print axioms actual_no_later162
#print axioms sorted162
#print axioms lex_no_later162
end D5PinnedSelectedLexCore
