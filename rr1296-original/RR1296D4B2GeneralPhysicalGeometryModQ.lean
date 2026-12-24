import RR1296D4B2GeneralGeometryPhysicalMatrix
import D6SourceGeneralVmat
namespace RR1296D4B2GeneralPhysicalGeometryModQ
open Matrix Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualProjective D6Tag1PhysicalVmat D6ActualVmat D6ActualProjectedTagOne D6PhysicalActualELiteral GammaActualFixedBasis AtlasD6GenericLabelBasis AtlasD6GenericLabelRows AtlasD6SourceCell AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6ActualIntegerAllInputs AtlasD6ActualLowerBank RR1296D4B2ActualProjectedKernelRawReverse RR1296D4B2ActualProjectedFieldMatrix RR1296D4B2ActualFourStageDField RR1296D4B2GeneralFieldBasisEval RR1296D4B2ActualEarlyGeometryDZ RR1296D4B2ActualGeometryPhysicalMatrix RR1296D4B2GeneralGeometryPhysicalMatrix
set_option maxHeartbeats 1200000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma actual_general_geometryV (p:ℕ)[Fact p.Prime](r:Nat)(B:LabelBasis r)(s:Start ℤ)(hqs:s.q=p)(hs:mapStart (Int.castRingHom ℚ) s=Qstart s.raw)
 (hLower:lower one s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num)=one)
 (u0 i0:ZMod p)(hu:((u s one).num:ZMod p)=u0)(hi:((ii s one).num:ZMod p)=i0)
 (x y:Fin 4→ZMod p)
 (hx:∀j,((projective one s.raw s.q j (s.pts.x j) (s.pts.y j) (s.pts.z j) (s.pts.E j)).1.num:ZMod p)=x j)
 (hy:∀j,((projective one s.raw s.q j (s.pts.x j) (s.pts.y j) (s.pts.z j) (s.pts.E j)).2.1.num:ZMod p)=y j):
 (sparseProject one (physicalVmatGeneral one r (fourStageD one s.raw s.q s.pts) (fourStageZ one s.raw s.q s.pts))
 (basisEvalGeneral one r B (u s one) (ii s one)) (basisKeepGeneral r B)).map (fun a=>(a.num:ZMod p))=
 generalGeometryV (generalMon r) B u0 i0 x y:=by
 let φ:=Int.castRingHom (ZMod p)
 obtain ⟨HD,HZ⟩:=actual_early_DZ_geometry p s hqs hs hLower x y hx hy
 have HV:=general_projected_field_full (generalMon r) B φ s.raw s.q s.pts (u s one) (ii s one)
 have E(a:Port (Fin 364) ℤ):value φ one a=(a.num:ZMod p):=by simp [value,m,φ]
 have EE : value φ one=(fun a:Port (Fin 364) ℤ=>(a.num:ZMod p)):=funext E
 rw [EE] at HV
 change (sparseProject one (labelVmat (generalMon r) one (fourStageD one s.raw s.q s.pts) (fourStageZ one s.raw s.q s.pts))
 (basisEval B one (u s one) (ii s one)) (basisKeep B)).map (fun a=>(a.num:ZMod p))=_ 
 rw [HV]
 simp only [hu,hi]
 unfold generalGeometryV
 have ED:(fun j=>pol φ one (fourStageD one s.raw s.q s.pts j))=geometryD y:=funext HD
 have EZ:(fun j=>pol φ one (fourStageZ one s.raw s.q s.pts j))=geometryZ x y:=funext HZ
 rw [EZ]
 exact general_physical_congr_D _ _ _ ED _ _ _ _
#print axioms actual_general_geometryV
end RR1296D4B2GeneralPhysicalGeometryModQ


