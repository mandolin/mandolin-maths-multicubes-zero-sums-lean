import D6SourceSevenUnit3CoeffLift
set_option linter.all false
namespace AtlasD6SevenActual
open MvPolynomial
theorem unit3_gate_perturbed_coeff {σ:Type*}(S V z r u D:MvPolynomial σ ℤ)
 (row b:Fin 8→MvPolynomial σ ℤ)(m3:MvPolynomial σ ℤ)
 (hrow:row=unit3row S V z r u D)
 (sh:Fin 8→MvPolynomial σ ℤ)(hsh:∀j,b j=row j+9*sh j)
 (hm3:m3=m3Perturb (row 0) (row 1) (row 6) (row 7) (unit3M3 S V r u D) (sh 0) (sh 1) (sh 6) (sh 7))
 (hv:modP 3 (V*D)≠0)(k:Fin 5):
 C ((3:ℤ)^5)∣faceSeedRow b k:=by
 have hm0:row 6^2+row 0*row 1*(row 7)^2=3*unit3M3 S V r u D:=by
   rw [hrow]
   exact unit3_m_actual S V z r u D
 rw [pow_two,pow_two] at hm0
 have hm1:=unit3_m_perturb (row 0) (row 1) (row 6) (row 7) (unit3M3 S V r u D) (sh 0) (sh 1) (sh 6) (sh 7) (by simpa only [mul_assoc] using hm0)
 have hm:b 6*b 6+b 0*b 1*(b 7*b 7)=3*m3:=by
   rw [hsh 0,hsh 1,hsh 6,hsh 7,hm3]
   simpa only [pow_two,mul_assoc] using hm1
 apply small3_coeff_lift b m3 hm k
 have h3:(3:MvPolynomial σ (ZMod 3))=0 := CharP.cast_eq_zero _ 3
 have h9:(9:MvPolynomial σ (ZMod 3))=0:=by linear_combination 3*h3
 have hb:(fun j:Fin 8=>modP 3 (b j))=unit3row (modP 3 S) (modP 3 V) (modP 3 z) (modP 3 r) (modP 3 u) (modP 3 D):=by
   funext j
   rw [hsh j,hrow,map_add,map_mul,map_ofNat,h9,zero_mul,add_zero,map_unit3row]
 have hM:modP 3 m3=unit3M3 (modP 3 S) (modP 3 V) (modP 3 r) (modP 3 u) (modP 3 D):=by
   rw [hm3]
   unfold m3Perturb
   rw [map_add,map_mul,map_ofNat,h3,zero_mul,add_zero,map_m3]
 have hs':modP 3 V*modP 3 D≠0:=by simpa only [map_mul] using hv
 have hzero:=unit3_small3_zero (modP 3 S) (modP 3 V) (modP 3 z) (modP 3 r) (modP 3 u) (modP 3 D) hs'
 rw [map_small3Row,hb,hM]
 change (small3Row _ _) = 0 at hzero
 rw [hzero]
 rfl
#print axioms unit3_gate_perturbed_coeff
end AtlasD6SevenActual
