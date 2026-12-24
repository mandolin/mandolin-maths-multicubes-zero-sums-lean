import D5InitialProjectiveBound
import D5CubicQuadProper
namespace D5InitialTangentChart
open D5NoPlaneDimension D5HyperplaneCubic D5CubicQuadProper
open scoped BigOperators
set_option maxHeartbeats 1000000
variable {K:Type}[Field K][CharZero K]
/-- Rational tangent hyperplane chart: solve the one pivot coordinate
exactly, preserving the four other input coordinates. -/
def chart (w:Fin 5→K)(i:Fin 5)(x:Fin 4→K):Fin 5→K:=
    i.insertNth (-(∑ j:Fin 4,w (i.succAbove j)*x j)/w i) x
theorem chart_pivot (w:Fin 5→K)(i:Fin 5)(x:Fin 4→K):
    chart w i x i= -(∑ j:Fin 4,w (i.succAbove j)*x j)/w i:=by simp [chart,Fin.insertNth_apply_same]
theorem chart_other (w:Fin 5→K)(i:Fin 5)(x:Fin 4→K)(j:Fin 4):
    chart w i x (i.succAbove j)=x j:=by simp [chart,Fin.insertNth_apply_succAbove]
theorem chart_inj (w:Fin 5→K)(i:Fin 5):Function.Injective (chart w i):=by
  intro x y H
  funext j
  have E:=congrFun H (i.succAbove j)
  simpa [chart_other] using E
noncomputable def chartLinear (w:Fin 5→K)(i:Fin 5):V4 K→ₗ[K]V K where
  toFun:=chart w i
  map_add':=by
    intro x y
    funext j
    by_cases hj:j=i
    · subst j
      simp only [Pi.add_apply,chart_pivot,mul_add,Finset.sum_add_distrib]
      ring
    · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
      simp [chart_other]
  map_smul':=by
    intro a x
    funext j
    by_cases hj:j=i
    · subst j
      simp only [Pi.smul_apply,smul_eq_mul,chart_pivot]
      have E:(∑ j:Fin 4,w (i.succAbove j)*(a*x j))=a*(∑ j:Fin 4,w (i.succAbove j)*x j):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j h
        ring
      rw [E]
      simp only [RingHom.id_apply]
      ring
    · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
      simp [chart_other]
theorem chart_linear_apply (w:Fin 5→K)(i:Fin 5)(x:Fin 4→K):chartLinear w i x=chart w i x:=rfl
theorem chart_zero (w:Fin 5→K)(i:Fin 5)(hi:w i≠0)(x:Fin 4→K):
    ∑ j:Fin 5,w j*chart w i x j=0:=by
  rw [Fin.sum_univ_succAbove _ i]
  simp only [chart_pivot,chart_other]
  field_simp [hi]
  ring
theorem chart_recover (w A:Fin 5→K)(i:Fin 5)(hi:w i≠0)
    (h:∑ j:Fin 5,w j*A j=0):
    chart w i (fun j=>A (i.succAbove j))=A:=by
  funext k
  by_cases hk:k=i
  · subst k
    rw [chart_pivot,div_eq_iff hi]
    rw [Fin.sum_univ_succAbove _ i] at h
    linear_combination -h
  · obtain ⟨j,rfl⟩:=Fin.exists_succAbove_eq hk
    exact chart_other _ _ _ _
theorem chart_range (P:Fin 5→K)(i:Fin 5)(hi:P i≠0):
    LinearMap.range (chartLinear (fun j=>P j^2) i)=LinearMap.ker (diagB P P):=by
  ext A
  constructor
  · intro H
    obtain ⟨x,rfl⟩:=LinearMap.mem_range.mp H
    apply LinearMap.mem_ker.mpr
    rw [diagB_apply]
    change (∑ j:Fin 5,P j*P j*chart (fun j=>P j^2) i x j)=0
    simpa [pow_two] using chart_zero (fun j=>P j^2) i (pow_ne_zero _ hi) x
  · intro H
    have E:=LinearMap.mem_ker.mp H
    rw [diagB_apply] at E
    change (∑ j:Fin 5,P j*P j*A j)=0 at E
    exact LinearMap.mem_range.mpr ⟨fun j=>A (i.succAbove j),chart_recover (fun j=>P j^2) A i (pow_ne_zero _ hi) (by simpa [pow_two] using E)⟩
/-- Base-change evaluation of the rational linear chart polynomial. -/
theorem lin_eval_chart (w:Fin 5→ℚ)(i j:Fin 5)(y:Fin 4→K):
    MvPolynomial.aeval y (linPoly ((LinearMap.proj j).comp (chartLinear w i)))=
      chart (fun k=>algebraMap ℚ K (w k)) i y j:=by
  unfold linPoly
  simp only [map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,LinearMap.comp_apply,LinearMap.proj_apply,chart_linear_apply]
  by_cases hj:j=i
  · subst j
    simp only [chart_pivot]
    have H(k:Fin 4):∑ l:Fin 4,w (i.succAbove l)*e4 k l=w (i.succAbove k):=by
      rw [Finset.sum_eq_single k]
      · simp [e4]
      · intro a ha hne;simp [e4,Pi.single_apply,hne]
      · simp
    simp only [H,map_div,map_neg,Fin.sum_univ_succ]
    simp only [div_eq_mul_inv,map_mul,map_inv₀,map_neg]
    ring
  · obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
    simp only [chart_other]
    rw [Finset.sum_eq_single k]
    · simp [e4]
    · intro a ha hne;simp [e4,Pi.single_apply,Ne.symm hne]
    · simp
#print axioms chart_inj
#print axioms chart_zero
#print axioms chart_recover
#print axioms chart_range
#print axioms lin_eval_chart
end D5InitialTangentChart


