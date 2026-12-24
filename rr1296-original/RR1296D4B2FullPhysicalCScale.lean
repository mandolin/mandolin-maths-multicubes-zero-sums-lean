import RR1296D4B2ActualGeneralActiveRowsScale
import RR1296D3BlockExhaustion
namespace RR1296D4B2FullPhysicalCScale
open Matrix Polynomial Multicubes RR1296D3BlockExhaustion RR1296D4B2ActualGeneralActiveRowsScale RR1296D4B2ActualEarlyGeometryDZ
variable {K:Type*}[Field K]
set_option maxHeartbeats 1200000
noncomputable def colW (b:RRLabel)(j:Fin (rrColumnCount (rrN b))):K:=
 let m:=(rrMonomials (rrN b)).getD j.val (0,0)
 (2:K)^m.1*32^m.2
noncomputable def rowScale (b:RRLabel)(j:Fin (rrRowCount (rrN b))):K:=
 let r:=(rrChartRows b).getD j.val (0,0)
 if r.1<9 then 1 else ((2:K)⁻¹)^r.2
noncomputable def fullPhysical (u i:K)(x y:Fin 4→K)(b:RRLabel):Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K:=
 fun r j=>
 let m:=(rrMonomials (rrN b)).getD j.val (0,0)
 let d:=(rrChartRows b).getD r.val (0,0)
 if d.1<9 then rrChartEntry u i x y (rrN b) d m*colW b j
 else if hg:d.1-9<4 then
 ((X^m.1*(geometryZ x y ⟨d.1-9,hg⟩)^m.2)%ₘ (geometryD y ⟨d.1-9,hg⟩)).coeff d.2
 else 0
lemma fullPhysical_scale_entry (u i:K)(x y:Fin 4→K)(b:RRLabel)(h2:(2:K)≠0)(hy:y 3+2≠0)
 (r:Fin (rrRowCount (rrN b)))(j:Fin (rrColumnCount (rrN b))):
 fullPhysical u i x y b r j=rowScale b r*rrChartMatrix u i x y b r j*colW b j:=by
 have hm:=descriptor_of_row b r
 let d:=(rrChartRows b).getD r.val (0,0)
 let m:=(rrMonomials (rrN b)).getD j.val (0,0)
 have hd:(d.1<9)∨(¬d.1<9 ∧ d.1-9<4):=by
  rcases (descriptor_mem_iff b d.1 d.2).mp hm with ⟨g,he,h⟩|⟨g,he,h⟩
  · left;omega
  · right;omega
 rcases hd with hd|⟨hd,hg⟩
 · change ((rrChartRows b).getD r.val (0,0)).1<9 at hd
   simp only [fullPhysical,rowScale,rrChartMatrix,if_pos hd,one_mul]
 · simp only [fullPhysical,rowScale,rrChartMatrix,d,hd,if_false,dif_pos hg]
   unfold rrChartEntry
   rw [dif_neg hd,dif_pos hg]
   exact actual_general_active_row_scale x y ⟨d.1-9,hg⟩ m.1 m.2 d.2 h2 hy
lemma fullPhysical_leading_nonzero (u i:K)(x y:Fin 4→K)(b:RRLabel)(h2:(2:K)≠0)(hy:y 3+2≠0)
 (lead:Fin (rrRowCount (rrN b))→Fin (rrColumnCount (rrN b)))
 (hd:((rrChartMatrix u i x y b).submatrix id lead).det≠0):
 ((fullPhysical u i x y b).submatrix id lead).det≠0:=by
 have H:((fullPhysical u i x y b).submatrix id lead)=
  diagonal (rowScale b)*((rrChartMatrix u i x y b).submatrix id lead)*diagonal (fun j=>colW b (lead j)):=by
  ext r j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  exact fullPhysical_scale_entry u i x y b h2 hy r (lead j)
 have h32:(32:K)≠0:=by rw [show (32:K)=2^5 by ring];exact pow_ne_zero _ h2
 have hr:∀r,rowScale (K:=K) b r≠0:=by
  intro r;dsimp only [rowScale];split <;> simp [pow_ne_zero,inv_ne_zero,h2]
 have hc:∀j,colW (K:=K) b j≠0:=by
  intro j;unfold colW
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h32)
 rw [H,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
 exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _=>hr j)) hd)
  (Finset.prod_ne_zero_iff.mpr (fun j _=>hc (lead j)))
#print axioms fullPhysical_scale_entry
#print axioms fullPhysical_leading_nonzero
end RR1296D4B2FullPhysicalCScale


