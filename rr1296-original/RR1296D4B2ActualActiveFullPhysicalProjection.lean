import RR1296D4B2GeneralActiveRowOrder
import RR1296D4B2FullPhysicalCScale
import RR1296D4B2OldRowsFromCKernel
namespace RR1296D4B2ActualActiveFullPhysicalProjection
open Matrix Polynomial Multicubes AtlasD6SourceCell AtlasD6GenericLabelRows AtlasD6GenericLabelBasis D6ActualVmat D6ActualProjectedTagOne GammaActualFixedBasis RR1296D4B2ActualEarlyGeometryDZ RR1296D4B2GeneralGeometryPhysicalMatrix RR1296D4B2ActualGeometryPhysicalMatrix RR1296D4B2GeneralActiveRowOrder RR1296D4B2FullPhysicalCScale RR1296D4B2OldRowsFromCKernel RR1296D4B2GeneralABMonomialOrder RR1296D4B2ActualGeneralLabelShape
variable {K:Type*}[Field K]
set_option maxHeartbeats 1600000
def cColAB (b:RRLabel):Fin ((labelRank (tagOfLabel b)+4)+(labelRank (tagOfLabel b)+2)+labelRank (tagOfLabel b))≃Fin (rrColumnCount (rrN b)):=cCol b
def activeIndex (b:RRLabel)(j:Fin 18):Fin (rrRowCount (rrN b)):=
 ⟨(fixedDescriptors b).length+j.val,by have H:=fixed_descriptor_length b;omega⟩
lemma activeIndex_read (b:RRLabel)(g:Fin 4)(h:Fin (width g)):
 (rrChartRows b).getD (activeIndex b (row g h)).val (0,0)=(9+g.val,h.val):=by
 obtain ⟨r,hr,hread⟩:=actual_active_index b g h
 have H:r=activeIndex b (row g h):=Fin.ext hr
 rw [←H];exact hread
lemma actual_active_fullPhysical_entry (u i:K)(x y:Fin 4→K)(b:RRLabel)(g:Fin 4)(h:Fin (width g))(j:Fin ((labelRank (tagOfLabel b)+4)+(labelRank (tagOfLabel b)+2)+labelRank (tagOfLabel b))):
 fullPhysical u i x y b (activeIndex b (row g h)) (cColAB b j)=
 ((X^(generalMon (labelRank (tagOfLabel b)) j).1 * (geometryZ x y g)^(generalMon (labelRank (tagOfLabel b)) j).2.val)%ₘ (geometryD y g)).coeff h.val:=by
 unfold fullPhysical
 dsimp only
 have HM:(rrMonomials (rrN b)).getD (cColAB b j).val (0,0)=generalAB (labelRank (tagOfLabel b)) j:=actual_AB_C_col b j
 rw [activeIndex_read b g h,HM,generalAB_eq_Mon]
 have H:¬9+g.val<9:=by omega
 have H2:9+g.val-9<4:=by omega
 rw [if_neg H,dif_pos H2]
 have he:(⟨9+g.val-9,H2⟩:Fin 4)=g:=by apply Fin.ext;change 9+g.val-9=g.val;omega
 rw [he]
lemma actual_general_geometry_projection (u i:K)(x y:Fin 4→K)(b:RRLabel)(T:LabelBasis (labelRank (tagOfLabel b))):
 generalGeometryV (generalMon (labelRank (tagOfLabel b))) T u i x y=
 (fullPhysical u i x y b).submatrix (activeIndex b) (cColAB b)* fixedEval u i (basisData T):=by
 ext r c
 unfold generalGeometryV labelPhysical
 simp only [Matrix.mul_apply]
 apply Finset.sum_congr rfl
 intro j _
 let p:=rowE.symm r
 have H:row p.1 p.2=r:=rowE.apply_symm_apply r
 change (stacked (geometryD y) (geometryZ x y) (fun g=>(geometryD_monic_degree y g).2)
   (fun j=>((generalMon (labelRank (tagOfLabel b)) j).1,(generalMon (labelRank (tagOfLabel b)) j).2.val)) p j)*
   fixedEval u i (basisData T) j c=fullPhysical u i x y b (activeIndex b r) (cColAB b j)*fixedEval u i (basisData T) j c
 rw [←H,actual_active_fullPhysical_entry]
 rfl
#print axioms actual_active_fullPhysical_entry
#print axioms actual_general_geometry_projection
end RR1296D4B2ActualActiveFullPhysicalProjection



