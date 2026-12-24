import RR1296D4B2ActualFourStageDField
namespace RR1296D4B2ActualProjectedFieldFull
open Matrix Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualBasisPort D6Tag1ActualBasis D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6ActualVmat D6ActualProjectedTagOne D6PhysicalActualELiteral GammaActualFixedBasis RR1296D4B2ActualProjectedKernelRawReverse RR1296D4B2ActualProjectedFieldMatrix RR1296D4B2ActualFourStageDField
set_option maxHeartbeats 900000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma actual_projected_field_full (p:ℕ)[Fact p.Prime](raw:Fin 364→ℤ)(q:ℤ)(P:FourLowerPorts ℤ)(u i:PT):
 let φ:=Int.castRingHom (ZMod p)
 let hn:=fun j=>(actual_fourStageD_monic_field φ one raw q P j).2
 (actualV one raw q P u i).map (fun a=>(a.num:ZMod p))=
 physical (fun j=>pol φ one (fourStageD one raw q P j)) (fun j=>pol φ one (fourStageZ one raw q P j)) hn
 (fun j=>((tag1m j).1,(tag1m j).2.val)) (fixedEval (u.num:ZMod p) (i.num:ZMod p) sourceBasis):=by
 exact actual_projected_field_matrix p raw q P u i (fun j=>(actual_fourStageD_monic_field _ one raw q P j).1) _
#print axioms actual_projected_field_full
end RR1296D4B2ActualProjectedFieldFull
