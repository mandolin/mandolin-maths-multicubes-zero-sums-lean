import D5AffinePolynomial
namespace D5HyperplaneCubic
open scoped BigOperators
open D5NoPlaneDimension D5NoLinearFactor D5AffinePolynomial
open MvPolynomial
variable {K:Type*} [Field K] [Infinite K]
abbrev V4 (K:Type*) := Fin 4→K
def e4 (i:Fin 4):V4 K := Pi.single i 1

theorem basis_expand (x:V4 K) : x=∑j,x j•e4 j := by
  classical
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [e4]
  · intro j hj hji
    simp [e4,Pi.single_apply,Ne.symm hji,hji]
  · simp

noncomputable def linPoly (L:V4 K→ₗ[K]K):MvPolynomial (Fin 4) K :=
  ∑j,C (L (e4 j))*X j

theorem eval_linPoly (L:V4 K→ₗ[K]K)(x:V4 K):eval x (linPoly L)=L x := by
  have H:=congrArg L (basis_expand x)
  rw [map_sum] at H
  simp only [map_smul,smul_eq_mul] at H
  simpa [linPoly,eval_sum,mul_comm] using H.symm

theorem linPoly_homogeneous (L:V4 K→ₗ[K]K):(linPoly L).IsHomogeneous 1 := by
  unfold linPoly
  exact IsHomogeneous.sum _ _ _ (fun j _=>isHomogeneous_C_mul_X _ _)

noncomputable def chartC (I:V4 K→ₗ[K]V K):MvPolynomial (Fin 4) K :=
  ∑i,(linPoly ((LinearMap.proj i).comp I))^3

theorem eval_chartC (I:V4 K→ₗ[K]V K)(x:V4 K):
    eval x (chartC I)=D5NoPlaneDimension.C (I x) := by
  simp [chartC,eval_sum,eval_linPoly,D5NoPlaneDimension.C]

theorem chartC_homogeneous (I:V4 K→ₗ[K]V K):(chartC I).IsHomogeneous 3 := by
  unfold chartC
  apply IsHomogeneous.sum
  intro i hi
  simpa using (linPoly_homogeneous ((LinearMap.proj i).comp I)).pow 3

theorem chartC_ne_zero (I:V4 K→ₗ[K]V K)(hI:Function.Injective I)(h6:(6:K)≠0):
    chartC I≠0 := by
  intro H
  have hC:∀x∈LinearMap.range I,D5NoPlaneDimension.C x=0 := by
    intro x hx
    obtain ⟨y,rfl⟩:=LinearMap.mem_range.mp hx
    rw [←eval_chartC,H,map_zero]
  have hdim:=no_plane_dim (LinearMap.range I) h6 hC
  rw [LinearMap.finrank_range_of_inj hI,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  omega

theorem chartC_degree (I:V4 K→ₗ[K]V K)(hI:Function.Injective I)(h6:(6:K)≠0):
    (chartC I).totalDegree=3 :=
  (chartC_homogeneous I).totalDegree (chartC_ne_zero I hI h6)

theorem not_all_ker_chartC_zero (I:V4 K→ₗ[K]V K)(hI:Function.Injective I)
    (L:V4 K→ₗ[K]K)(h6:(6:K)≠0):
    ¬∀x:V4 K,L x=0→D5NoPlaneDimension.C (I x)=0 := by
  intro H
  let W:=LinearMap.ker L
  let f:W→ₗ[K]V K:=I.comp W.subtype
  have hf:Function.Injective f := hI.comp W.subtype_injective
  have hC:∀x∈LinearMap.range f,D5NoPlaneDimension.C x=0 := by
    intro x hx
    obtain ⟨y,rfl⟩:=LinearMap.mem_range.mp hx
    exact H (y:V4 K) (LinearMap.mem_ker.mp y.property)
  have hd:=no_plane_dim (LinearMap.range f) h6 hC
  rw [LinearMap.finrank_range_of_inj hf] at hd
  have hr:Module.finrank K L.range≤1 := by simpa using Submodule.finrank_le L.range
  have hdim:=LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  change Module.finrank K (LinearMap.ker L)≤2 at hd
  omega

theorem cubic_third_difference (x y:V K):
    D5NoPlaneDimension.C (x+(3:K)•y)-3*D5NoPlaneDimension.C (x+(2:K)•y)+
    3*D5NoPlaneDimension.C (x+y)-D5NoPlaneDimension.C x=6*D5NoPlaneDimension.C y := by
  simp only [D5NoPlaneDimension.C,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem no_affine_linear_factor_chart (I:V4 K→ₗ[K]V K)(hI:Function.Injective I)
    (h6:(6:K)≠0)(a b:MvPolynomial (Fin 4) K)(ha:a.totalDegree=1):
    chartC I≠a*b := by
  intro H
  let L:=affineLinear a
  have hL:L≠0:=affineLinear_ne_zero a ha
  have hex:∃v:V4 K,L v≠0 := by
    by_contra! hn
    apply hL
    apply LinearMap.ext
    intro x
    exact hn x
  obtain ⟨v,hv⟩:=hex
  let x0:V4 K := (-a.coeff 0/L v)•v
  have hx0:L x0= -a.coeff 0 := by
    dsimp [x0]
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
  apply not_all_ker_chartC_zero I hI L h6
  intro y hy
  have hline(t:K):D5NoPlaneDimension.C (I (x0+t•y))=0 := by
    rw [←eval_chartC,H,map_mul,eval_affine a ha.le]
    change (a.coeff 0+L (x0+t•y))*eval (x0+t•y) b=0
    simp [hx0,hy]
  have H0:D5NoPlaneDimension.C (I x0)=0 := by simpa using hline 0
  have H1:D5NoPlaneDimension.C (I x0+I y)=0 := by simpa using hline 1
  have H2:D5NoPlaneDimension.C (I x0+(2:K)•I y)=0 := by simpa using hline 2
  have H3:D5NoPlaneDimension.C (I x0+(3:K)•I y)=0 := by simpa using hline 3
  have E:=cubic_third_difference (I x0) (I y)
  rw [H0,H1,H2,H3] at E
  have E0:(6:K)*D5NoPlaneDimension.C (I y)=0 := by simpa using E.symm
  exact (mul_eq_zero.mp E0).resolve_left h6

/-- The actual diagonal cubic restricted to every injective
    four-dimensional linear chart is irreducible. -/
theorem chartC_irreducible (I:V4 K→ₗ[K]V K)(hI:Function.Injective I)(h6:(6:K)≠0):
    Irreducible (chartC I) :=
  cubic_irreducible_of_no_linear_factor _ (chartC_degree I hI h6)
    (no_affine_linear_factor_chart I hI h6)

#print axioms basis_expand
#print axioms eval_chartC
#print axioms chartC_degree
#print axioms not_all_ker_chartC_zero
#print axioms cubic_third_difference
#print axioms no_affine_linear_factor_chart
#print axioms chartC_irreducible
end D5HyperplaneCubic
