import RR1296D4B2ActualPointReverse
import RR1296D4B2ActualSameQIdealKernel
namespace RR1296D4B2ActualSameQRead
open RR1296D4B2ActualPointReverse GammaActualRawAST.Cof137
variable {K S:Type*}[Field K][CommRing S][Algebra K S]
/-- Actual source witness W=-A at C=γ=1. With source β=1+A vanishing at q,
    any old-basis multiplier has common nonzero χ(adjβ·1) residue. -/
theorem actual_read_common_scale (ev:S→ₐ[K]K) (chi:S→ₗ[K]K) (E C A:S) (scale:K)
    (heig:∀ z:S,z*E=algebraMap K S (ev z)*E) (hA:ev (1+A)=0)
    (hC:C=algebraMap K S scale*E) (hs:scale≠0) (hc:chi E≠0) :
    scale*chi E≠0 ∧ ∀ z:S,chi (C*(-A*z))=(scale*chi E)*ev z := by
  refine ⟨mul_ne_zero hs hc,?_⟩
  intro z
  have hA1:ev (-A)=1 := by
    have H : 1+ev A=0:=by simpa using hA
    rw [map_neg];linear_combination -H
  have E1:C*(-A*z)=algebraMap K S scale*((-A*z)*E) := by rw [hC];ring
  have Hz:ev (-A*z)=ev z := by rw [map_mul,hA1,one_mul]
  rw [E1,heig,Hz,←Algebra.smul_def,←Algebra.smul_def,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring
theorem actual_read_four_points (ev:S→ₐ[K]K) (chi:S→ₗ[K]K) (E C A:S) (scale:K)
    (heig:∀ z:S,z*E=algebraMap K S (ev z)*E) (hA:ev (1+A)=0)
    (hC:C=algebraMap K S scale*E) (hs:scale≠0) (hc:chi E≠0) (h16:(16:K)≠0)
    (r:K) (v:Fin 4→Block K) (T:Fin 4→S) (a b d y:Fin 4→K)
    (hP:∀j,r*(v j).P=a j*b j) (hZ:∀j,r*(v j).Z=d j*(b j)^3) (hY:∀j,(v j).Y=y j) :
    ∃ lam:K,lam≠0 ∧ ∀ j,pointCoors r (v j) 0 (chi (C*(-A*T j))/16) 0 (chi (C*(-A*1))/16)=
      (lam*(a j*b j*ev (T j)),lam*y j,lam*(d j*(b j)^3*ev (T j))) := by
  obtain ⟨hscale,H⟩:=actual_read_common_scale ev chi E C A scale heig hA hC hs hc
  refine ⟨scale*chi E,hscale,?_⟩
  intro j
  apply actual_point_same_q r (v j) _ 0 _ _ (ev (T j)) (a j) (d j*(b j)^2) (b j) (y j) (d j) (hP j) (hZ j) (hY j)
  · rw [H];field_simp
  · rw [H,map_one,mul_one];field_simp
#print axioms actual_read_common_scale
#print axioms actual_read_four_points
end RR1296D4B2ActualSameQRead

