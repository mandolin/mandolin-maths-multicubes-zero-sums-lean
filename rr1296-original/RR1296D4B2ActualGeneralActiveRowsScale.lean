import RR1296D4B2GeneralPhysicalGeometryModQ
import RR1296D3Tag1Project
namespace RR1296D4B2ActualGeneralActiveRowsScale
open Matrix Polynomial Multicubes AtlasD6GenericLabelRows RR1296D4B2ActualEarlyGeometryDZ RR1296D3PhysicalFibers RR1296D3ActualActiveRows
variable {K:Type*}[Field K]
set_option maxHeartbeats 1000000
lemma actual_geometryD_physD (y:Fin 4→K)(g:Fin 4):geometryD y g=physD y g:=by
 fin_cases g <;> simp [geometryD,physD,sub_eq_add_neg,map_neg,map_ofNat]
lemma actual_geometryZ_physZ (x y:Fin 4→K)(g:Fin 4):geometryZ x y g=physZ x y g:=by
 fin_cases g <;> simp [geometryZ,physZ,map_mul,map_ofNat]
 ring
lemma actual_general_active_row_scale (x y:Fin 4→K)(g:Fin 4)(a b h:Nat)
 (h2:(2:K)≠0)(hy:y 3+2≠0):
 ((X^a*(geometryZ x y g)^b)%ₘ (geometryD y g)).coeff h=
 ((2:K)⁻¹)^h*rrVariableJet y (rrVariableZ x y) g h a b*((2:K)^a*32^b):=by
 rw [actual_geometryD_physD,actual_geometryZ_physZ]
 exact actual_all_four_active_rows_scale x y g a b h h2 hy
#print axioms actual_general_active_row_scale
end RR1296D4B2ActualGeneralActiveRowsScale

