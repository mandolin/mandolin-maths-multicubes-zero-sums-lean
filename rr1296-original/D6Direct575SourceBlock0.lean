import D6Direct575Source
namespace D6Direct575SourceRows
open D6Direct575Data D6Direct575Source D6DirectWeightedBasisCore RR1296Portable
set_option maxRecDepth 30000
set_option maxHeartbeats 0
local instance (p:Fin n→Prop) [d:(i:Fin n)→Decidable (p i)] : Decidable (∀ i,p i) := RR1296Portable.finForallDecidable n p d
theorem source0 (j:Nat)(hj:j<42):rowAt 0 j=sourceRow 0 j:=by
 unfold rowAt
 rw [r0_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r0=_
 rw [←D6Direct574Data.r0_exact]
 change D6Direct574Data.rowAt 0 j=_
 rw [D6Direct574SourceAll.rowAt_source 0 j (by decide) hj]
 rfl
#print axioms source0
theorem source1 (j:Nat)(hj:j<42):rowAt 1 j=sourceRow 1 j:=by
 unfold rowAt
 rw [r1_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r1=_
 rw [←D6Direct574Data.r1_exact]
 change D6Direct574Data.rowAt 1 j=_
 rw [D6Direct574SourceAll.rowAt_source 1 j (by decide) hj]
 rfl
#print axioms source1
theorem source2 (j:Nat)(hj:j<42):rowAt 2 j=sourceRow 2 j:=by
 unfold rowAt
 rw [r2_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r2=_
 rw [←D6Direct574Data.r2_exact]
 change D6Direct574Data.rowAt 2 j=_
 rw [D6Direct574SourceAll.rowAt_source 2 j (by decide) hj]
 rfl
#print axioms source2
theorem source3 (j:Nat)(hj:j<42):rowAt 3 j=sourceRow 3 j:=by
 unfold rowAt
 rw [r3_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r3=_
 rw [←D6Direct574Data.r3_exact]
 change D6Direct574Data.rowAt 3 j=_
 rw [D6Direct574SourceAll.rowAt_source 3 j (by decide) hj]
 rfl
#print axioms source3
theorem source4 (j:Nat)(hj:j<42):rowAt 4 j=sourceRow 4 j:=by
 unfold rowAt
 rw [r4_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r4=_
 rw [←D6Direct574Data.r4_exact]
 change D6Direct574Data.rowAt 4 j=_
 rw [D6Direct574SourceAll.rowAt_source 4 j (by decide) hj]
 rfl
#print axioms source4
theorem source5 (j:Nat)(hj:j<42):rowAt 5 j=sourceRow 5 j:=by
 unfold rowAt
 rw [r5_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r5=_
 rw [←D6Direct574Data.r5_exact]
 change D6Direct574Data.rowAt 5 j=_
 rw [D6Direct574SourceAll.rowAt_source 5 j (by decide) hj]
 rfl
#print axioms source5
theorem source6 (j:Nat)(hj:j<42):rowAt 6 j=sourceRow 6 j:=by
 unfold rowAt
 rw [r6_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r6=_
 rw [←D6Direct574Data.r6_exact]
 change D6Direct574Data.rowAt 6 j=_
 rw [D6Direct574SourceAll.rowAt_source 6 j (by decide) hj]
 rfl
#print axioms source6
theorem source7 (j:Nat)(hj:j<42):rowAt 7 j=sourceRow 7 j:=by
 unfold rowAt
 rw [r7_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r7=_
 rw [←D6Direct574Data.r7_exact]
 change D6Direct574Data.rowAt 7 j=_
 rw [D6Direct574SourceAll.rowAt_source 7 j (by decide) hj]
 rfl
#print axioms source7
theorem source8 (j:Nat)(hj:j<42):rowAt 8 j=sourceRow 8 j:=by
 unfold rowAt
 rw [r8_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r8=_
 rw [←D6Direct574Data.r8_exact]
 change D6Direct574Data.rowAt 8 j=_
 rw [D6Direct574SourceAll.rowAt_source 8 j (by decide) hj]
 rfl
#print axioms source8
theorem source9 (j:Nat)(hj:j<42):rowAt 9 j=sourceRow 9 j:=by
 unfold rowAt
 rw [r9_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r9=_
 rw [←D6Direct574Data.r9_exact]
 change D6Direct574Data.rowAt 9 j=_
 rw [D6Direct574SourceAll.rowAt_source 9 j (by decide) hj]
 rfl
#print axioms source9
theorem source10 (j:Nat)(hj:j<42):rowAt 10 j=sourceRow 10 j:=by
 unfold rowAt
 rw [r10_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r10=_
 rw [←D6Direct574Data.r10_exact]
 change D6Direct574Data.rowAt 10 j=_
 rw [D6Direct574SourceAll.rowAt_source 10 j (by decide) hj]
 rfl
#print axioms source10
theorem source11 (j:Nat)(hj:j<42):rowAt 11 j=sourceRow 11 j:=by
 unfold rowAt
 rw [r11_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r11=_
 rw [←D6Direct574Data.r11_exact]
 change D6Direct574Data.rowAt 11 j=_
 rw [D6Direct574SourceAll.rowAt_source 11 j (by decide) hj]
 rfl
#print axioms source11
theorem source12 (j:Nat)(hj:j<42):rowAt 12 j=sourceRow 12 j:=by
 unfold rowAt
 rw [r12_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r12=_
 rw [←D6Direct574Data.r12_exact]
 change D6Direct574Data.rowAt 12 j=_
 rw [D6Direct574SourceAll.rowAt_source 12 j (by decide) hj]
 rfl
#print axioms source12
theorem source13 (j:Nat)(hj:j<42):rowAt 13 j=sourceRow 13 j:=by
 unfold rowAt
 rw [r13_exact]
 change D6Direct522Data.lookup j D6Direct572Data.r13=_
 rw [←D6Direct572Data.r13_exact]
 change D6Direct572Data.rowAt 13 j=_
 rw [D6Direct572SourceAll.rowAt_source 13 j (by decide) hj]
 rfl
#print axioms source13
theorem source14 (j:Nat)(hj:j<42):rowAt 14 j=sourceRow 14 j:=by
 unfold rowAt
 rw [r14_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r13=_
 rw [←D6Direct574Data.r13_exact]
 change D6Direct574Data.rowAt 13 j=_
 rw [D6Direct574SourceAll.rowAt_source 13 j (by decide) hj]
 rfl
#print axioms source14
theorem source15 (j:Nat)(hj:j<42):rowAt 15 j=sourceRow 15 j:=by
 unfold rowAt
 rw [r15_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r14=_
 rw [←D6Direct574Data.r14_exact]
 change D6Direct574Data.rowAt 14 j=_
 rw [D6Direct574SourceAll.rowAt_source 14 j (by decide) hj]
 rfl
#print axioms source15
theorem source16 (j:Nat)(hj:j<42):rowAt 16 j=sourceRow 16 j:=by
 unfold rowAt
 rw [r16_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r15=_
 rw [←D6Direct574Data.r15_exact]
 change D6Direct574Data.rowAt 15 j=_
 rw [D6Direct574SourceAll.rowAt_source 15 j (by decide) hj]
 rfl
#print axioms source16
theorem source17 (j:Nat)(hj:j<42):rowAt 17 j=sourceRow 17 j:=by
 unfold rowAt
 rw [r17_exact]
 change D6Direct522Data.lookup j D6Direct574Data.r16=_
 rw [←D6Direct574Data.r16_exact]
 change D6Direct574Data.rowAt 16 j=_
 rw [D6Direct574SourceAll.rowAt_source 16 j (by decide) hj]
 rfl
#print axioms source17
end D6Direct575SourceRows
