import RR1296D4B2ActualFieldBasisEval
namespace RR1296D4B2ActualProjectedFieldMatrix
open Matrix Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualBasisPort D6Tag1ActualBasis D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6ActualVmat D6ActualProjectedTagOne D6PhysicalActualELiteral GammaActualFixedBasis RR1296D4B2ActualFieldBasisEval RR1296D4B2ActualProjectedKernelRawReverse
set_option maxHeartbeats 1200000
abbrev PT:=Port (Fin 364) ℤ
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma actual_projected_field_matrix (p:ℕ)[Fact p.Prime](raw:Fin 364→ℤ)(q:ℤ)(P:FourLowerPorts ℤ)(u i:PT)
 (hm:∀j,(pol (Int.castRingHom (ZMod p)) one (fourStageD one raw q P j)).Monic)
 (hn:∀j,(pol (Int.castRingHom (ZMod p)) one (fourStageD one raw q P j)).natDegree=width j):
 (actualV one raw q P u i).map (fun a=>(a.num:ZMod p))=
 physical (fun j=>pol (Int.castRingHom (ZMod p)) one (fourStageD one raw q P j)) (fun j=>pol (Int.castRingHom (ZMod p)) one (fourStageZ one raw q P j)) hn
 (fun j=>((tag1m j).1,(tag1m j).2.val)) (fixedEval (u.num:ZMod p) (i.num:ZMod p) sourceBasis):=by
 let ψ:=Int.castRingHom (ZMod p)
 have h1:∀j:Fin 364,ψ (one j)≠0:=by simp [ψ]
 have HV:=actual_projected_rows_value ψ one h1 (fourStageD one raw q P) (fourStageZ one raw q P) hm hn (sourceBasisEval one u i) frozenKeep
   (fun r c hk=>sourceBasisEval_keep_zero_field ψ one h1 u i r c hk)
 have HB:=sourceBasisEval_value_field ψ one h1 u i
 rw [HB] at HV
 have E (a:PT):value ψ one a=(a.num:ZMod p):=by simp [value,m,ψ]
 rw [E u,E i] at HV
 have HE:(actualV one raw q P u i).map (fun a=>(a.num:ZMod p))=(actualV one raw q P u i).map (value ψ one):=by
  ext r c;exact (E _).symm
 rw [HE]
 exact HV
#print axioms actual_projected_field_matrix
end RR1296D4B2ActualProjectedFieldMatrix

