import RR1296D3ActiveSupportConditions
namespace RR1296D3SupportNonempty
open D3Isolated RR1296D3ActiveSupportConditions RR1296D3ActiveCurvePoints
variable {K : Type*} [Field K] [CharZero K]
theorem independent_active_good_open_nonempty [IsAlgClosed K] :
    ∃ x y : Fin 4 → K, goodParams x y ∧ supportConditions y ∧ x 0≠0 ∧ x 1≠0 := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (3/4:K) (by decide : 0<3)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (2:K) (by decide : 0<3)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (15/4:K) (by decide : 0<3)
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (21:K) (by decide : 0<3)
  let x : Fin 4 → K := ![a,b,c,d]
  let y : Fin 4 → K := ![2,3,4,5]
  have ha0 : a≠0 := by intro h; rw [h] at ha; norm_num at ha
  have hb0 : b≠0 := by intro h; rw [h] at hb; norm_num at hb
  have hc0 : c≠0 := by intro h; rw [h] at hc; norm_num at hc
  refine ⟨x,y,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [x,y,ha,hb,hc] <;> norm_num
  · change (5:K)^2=d^3+4
    norm_num [hd]
  · norm_num [y]
  · norm_num [y]
  · simpa [x] using hc0
  · change (5:K)+2≠0
    norm_num
  · change (5:K)-2≠0
    norm_num
  · change (2:K)*3≠1 ∧ (2:K)^2-2*4*2+1≠0 ∧ (2:K)^2+(2-5)/(2+5)≠0 ∧ 1-2*4*(3:K)+3^2≠0 ∧ 1+(2-5)/(2+5)*(3:K)^2≠0 ∧ ((2-5)/(2+5)-1:K)^2+4*((2-5)/(2+5):K)*4^2≠0
    norm_num
  · simpa [x] using ha0
  · simpa [x] using hb0
#print axioms independent_active_good_open_nonempty
end RR1296D3SupportNonempty