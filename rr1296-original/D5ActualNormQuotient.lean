import D5ActualNormGroups
namespace D5ActualNormQuotient
open QuotientGroup D5ActualNormGroups D5LocalNormGroups
open D5SixNormBridge D5NormCoeffExact D5CubicNormMap
variable {K:Type*}[Field K]
abbrev QBase (A:K):Type _:=Kˣ ⧸ normGroup A
abbrev QCub (d A:K):Type _:=(B d)ˣ ⧸ normGroup (AdjoinRoot.of (cubicP d) A)

noncomputable def resQ (d A:K):QBase A→*QCub d A:=
  QuotientGroup.map (normGroup A) _ (resU d) (res_norm d A)
noncomputable def normQ (d A:K):QCub d A→*QBase A:=
  QuotientGroup.map _ (normGroup A) (normU d) (norm_preserves d A)

theorem norm_res_cube_Q (d A:K)(x:QBase A):normQ d A (resQ d A x)=x^3:=by
  obtain ⟨u,rfl⟩:=QuotientGroup.mk'_surjective (normGroup A) x
  unfold normQ resQ
  rw [QuotientGroup.map_mk',QuotientGroup.map_mk,norm_res_cube]
  exact map_pow (QuotientGroup.mk' (normGroup A)) u 3

/-- In the nonsplit odd-cubic-field local case, the only external local
    reciprocity input is the true cardinality 2 of these actual norm
    quotients. The norm transitivity maps are not assumed. -/
theorem actual_cubic_norm_descent (d A:K)
    [Fintype (QBase A)][Fintype (QCub d A)]
    (h1:Fintype.card (QBase A)=2)(h2:Fintype.card (QCub d A)=2)
    (u:(B d)ˣ)(h:normU d u∈normGroup A):u∈normGroup (AdjoinRoot.of (cubicP d) A):=by
  have H:normQ d A (u:QCub d A)=1:=by
    change QuotientGroup.map _ (normGroup A) (normU d) (norm_preserves d A) (u:QCub d A)=1
    rw [QuotientGroup.map_mk,QuotientGroup.eq_one_iff]
    exact h
  have E:=cubic_local_norm_recovers_class (resQ d A) (normQ d A) h1 h2 (norm_res_cube_Q d A) (u:QCub d A) H
  exact (QuotientGroup.eq_one_iff u).1 E

#print axioms norm_res_cube_Q
#print axioms actual_cubic_norm_descent
end D5ActualNormQuotient

