import D6Direct565Source
namespace D6Direct565SourceAll
open D6Direct565Data D6Direct565Source
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
theorem source_new12 (j:Nat)(hj:j<54):rowAt 12 j=sourceRow 12 j:=by
 have H:=D6Direct564SourceAll.rowAt_source 11 j (by decide) hj
 unfold rowAt
 rw [r12_exact]
 unfold D6Direct564Data.rowAt at H
 rw [D6Direct564Data.r11_exact] at H
 exact H
theorem source_new13 (j:Nat)(hj:j<54):rowAt 13 j=sourceRow 13 j:=by
 have H:=D6Direct564SourceAll.rowAt_source 12 j (by decide) hj
 unfold rowAt
 rw [r13_exact]
 unfold D6Direct564Data.rowAt at H
 rw [D6Direct564Data.r12_exact] at H
 exact H
theorem rowAt_source (r j:Nat)(hr:r<30)(hj:j<54):rowAt r j=sourceRow r j:=by
 by_cases h:r=12
 · subst r;exact source_new12 j hj
 · by_cases hh:r=13
   · subst r;exact source_new13 j hj
   · exact source_old r j hr hj ⟨h,hh⟩
#print axioms source_new12
#print axioms source_new13
#print axioms rowAt_source
end D6Direct565SourceAll
