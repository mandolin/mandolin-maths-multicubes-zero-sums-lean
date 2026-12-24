import RR1296D4B2ActualGeometryPhysicalMatrix
import RR1296D4B2GeneralFieldBasisEval
import D6GenericLabelRows
namespace RR1296D4B2GeneralGeometryPhysicalMatrix
open Matrix Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalVmat D6ActualVmat D6ActualProjectedTagOne D6PhysicalActualELiteral GammaActualFixedBasis AtlasD6GenericLabelBasis AtlasD6GenericLabelRows RR1296D4B2ActualProjectedKernelRawReverse RR1296D4B2ActualProjectedFieldMatrix RR1296D4B2ActualFourStageDField RR1296D4B2GeneralFieldBasisEval RR1296D4B2ActualEarlyGeometryDZ RR1296D4B2ActualGeometryPhysicalMatrix RR1296D4B2ActualFieldBasisRead
set_option maxHeartbeats 1200000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
noncomputable def generalGeometryV {K:Type*}[Field K]{n:Nat}(m:Fin n→Nat×Fin 3)(B:Fin n→Fin 24→Fin 6→ℤ)(u0 i0:K)(x y:Fin 4→K):Matrix (Fin 18) (Fin 24) K:=
 labelPhysical (geometryD y) (geometryZ x y) (fun j=>(geometryD_monic_degree y j).2)
 (fun k=>((m k).1,(m k).2.val)) (fixedEval u0 i0 (basisData B))
lemma general_physical_congr_D {K:Type*}[Field K]{n:Nat}(D E Z:Fin 4→K[X])(h:D=E)
 (hn:∀j,(D j).natDegree=width j)(hn':∀j,(E j).natDegree=width j)
 (m:Fin n→Nat×Nat)(B:Matrix (Fin n) (Fin 24) K):
 labelPhysical D Z hn m B=labelPhysical E Z hn' m B:=by subst E;rfl
lemma general_projected_field_full {K:Type*}[Field K]{n:Nat}(m:Fin n→Nat×Fin 3)(B:Fin n→Fin 24→Fin 6→ℤ)
 (φ:ℤ→+*K)(raw:Fin 364→ℤ)(q:ℤ)(P:FourLowerPorts ℤ)(u i:Port (Fin 364) ℤ):
 let D:=fourStageD one raw q P
 let Z:=fourStageZ one raw q P
 let hn:=fun j=>(actual_fourStageD_monic_field φ one raw q P j).2
 (sparseProject one (labelVmat m one D Z) (basisEval B one u i) (basisKeep B)).map (value φ one)=
 labelPhysical (fun j=>pol φ one (D j)) (fun j=>pol φ one (Z j)) hn
 (fun k=>((m k).1,(m k).2.val)) (fixedEval (value φ one u) (value φ one i) (basisData B)):=by
 dsimp only
 rw [label_projected_rows_value m φ one (fun j=>by simp) _ _
 (fun j=>(actual_fourStageD_monic_field φ one raw q P j).1) _ _ _
 (fun r c=>general_basisKeep_zero_field B φ one (fun j=>by simp) u i r c)]
 rw [general_basisEval_field B φ one (fun j=>by simp)]
#print axioms general_projected_field_full
end RR1296D4B2GeneralGeometryPhysicalMatrix
