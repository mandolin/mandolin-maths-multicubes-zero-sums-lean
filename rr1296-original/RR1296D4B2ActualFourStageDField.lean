import RR1296D4B2ActualProjectedFieldMatrix
namespace RR1296D4B2ActualFourStageDField
open Polynomial D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6PhysicalMovingInputs D6Tag1ActualUpperPorts D6Tag1ActualProjective D6ActualVmat
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma actual_fourStageD_field {K:Type*}[Field K](φ:ℤ→+*K)(d raw:Fin 364→ℤ)(q:ℤ)(P:FourLowerPorts ℤ):
 let Y:=fun j=>(projective d raw q j (P.x j) (P.y j) (P.z j) (P.E j)).2.1
 ∀j,pol φ d (fourStageD d raw q P j)=movingDmath φ d raw q (Y 0) (Y 1) (Y 2) (Y 3) j:=by
 dsimp only
 let Y:=fun j=>(projective d raw q j (P.x j) (P.y j) (P.z j) (P.E j)).2.1
 obtain ⟨H0,H1,H2,H3⟩:=physical_moving_D_tapes φ d raw q (Y 0) (Y 1) (Y 2) (Y 3)
 intro j
 fin_cases j
 · change polyOf (value φ d ∘ dt0 (Y 0))=_
   exact H0
 · change polyOf (value φ d ∘ dt1 d raw q (Y 1))=_
   exact H1
 · change polyOf (value φ d ∘ dt2 (Y 2))=_
   exact H2
 · change polyOf (value φ d ∘ dt3 d raw q (Y 3))=_
   exact H3
lemma actual_fourStageD_monic_field {K:Type*}[Field K](φ:ℤ→+*K)(d raw:Fin 364→ℤ)(q:ℤ)(P:FourLowerPorts ℤ):
 ∀j,(pol φ d (fourStageD d raw q P j)).Monic ∧ (pol φ d (fourStageD d raw q P j)).natDegree=width j:=by
 intro j
 let Y:=fun j=>(projective d raw q j (P.x j) (P.y j) (P.z j) (P.E j)).2.1
 rw [actual_fourStageD_field φ d raw q P j]
 obtain ⟨h1,h2⟩:=moving_literal_monic_degree φ d raw q (Y 0) (Y 1) (Y 2) (Y 3) j
 have E:D6LiteralAdjMV.tag1SupportDegree j+1=width j:=by fin_cases j <;> decide
 exact ⟨h1,h2.trans E⟩
#print axioms actual_fourStageD_field
#print axioms actual_fourStageD_monic_field
end RR1296D4B2ActualFourStageDField

