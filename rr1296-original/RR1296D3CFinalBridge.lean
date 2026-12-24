import RR1296D3GuardedDegreeNine
namespace RR1296D3CFinalBridge
open Multicubes RR1296D2 RR1296D3ActiveCurvePoints RR1296D3GuardedDegreeNine
open scoped Matrix AlgebraicGeometry
variable {K : Type*} [Field K] [CharZero K]
/-- Literal definitions of C-line final source at commit 50b5fd50, renamed
    here to avoid reimporting/duplicating the full 4.30 aggregate. -/
def cEllipticLocus (x y:Fin 4→K) : Prop := ∀ j : Fin 4, let k : K := if j.val < 3 then 4 else 1; (k*y j)^2=(k*x j)^3+(if j.val<3 then 16 else 4)
def cActiveUnits (x y:Fin 4→K) : Prop := y 1≠0 ∧ x 2≠0 ∧ 2+y 3≠0 ∧ 2-y 3≠0
def cLeadingCols (b:RRLabel) : Fin (rrRowCount (rrN b))→Fin (rrColumnCount (rrN b)) := fun j=>⟨j.val,by have hj:=j.isLt;unfold rrRowCount at hj;unfold rrColumnCount;omega⟩
theorem c_leading_cols_eq (b:RRLabel):cLeadingCols b=rrFixedPivotCol b := by
  apply rrFixedPivot_matches b
  intro j;rfl
theorem c_det_exact (u i:K)(x y:Fin 4→K)(b:RRLabel) :
    (rrLeadingBlock b (rrChartMatrix u i x y b)).det=Matrix.det (fun r j=>rrChartMatrix u i x y b r (cLeadingCols b j)) := by
  congr 1
theorem c_locus_active_good_iff (x y:Fin 4→K) :
    goodParams x y ↔ cEllipticLocus x y ∧ cActiveUnits x y ∧ y 0≠0 := by
  constructor
  · rintro ⟨hE,h3,h0,h1,h2,hp,hm⟩
    refine ⟨?_,⟨h1,h2,by simpa [add_comm] using hp,?_⟩,h0⟩
    · intro j
      by_cases hj:j.val<3
      · let j':Fin 3:=⟨j.val,hj⟩
        have e:j'.castSucc=j := Fin.ext rfl
        have H:=hE j'
        rw [e] at H
        simp [hj]
        linear_combination 16*H
      · have e:j=3:=Fin.ext (by omega)
        subst j
        simpa using h3
    · intro E;apply hm;linear_combination -E
  · rintro ⟨hE,⟨h1,h2,hp,hm⟩,h0⟩
    refine ⟨?_,?_,h0,h1,h2,by simpa [add_comm] using hp,?_⟩
    · intro j
      have H:=hE j.castSucc
      simp [show (j.castSucc).val<3 from j.isLt] at H
      linear_combination (1/16:K)*H
    · have H:=hE 3
      simpa using H
    · intro E;apply hm;linear_combination -E
variable [IsAlgClosed K]
theorem guarded_finrank_from_c_det (u i:K)(x y:Fin 4→K)(b:RRLabel)
    (hu:u^3=2)(hi:i^2= -1)(h:actualSupportGuards u x y)
    (hdet:Matrix.det (fun r j=>rrChartMatrix u i x y b r (cLeadingCols b j))≠0):
    Module.finrank K (guardedDegreeNineSubmodule u i x y b hu hi h)=6 := by
  apply guarded_degree_nine_finrank_six u i x y b hu hi h
  rwa [c_det_exact]
#print axioms c_leading_cols_eq
#print axioms c_det_exact
#print axioms c_locus_active_good_iff
#print axioms guarded_finrank_from_c_det
end RR1296D3CFinalBridge


