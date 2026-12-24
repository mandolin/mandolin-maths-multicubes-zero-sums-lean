import D5RayCommonDenominator
import D5RayActualProduct
namespace D5RayNumberFieldLifts
open NumberField D5RayActualGroup D5RayCommonDenominator
open scoped NumberField
variable {E L:Type*}[Field E][NumberField E][Field L][NumberField L][Algebra E L]
theorem two_fields_denominator (s:Finset E)(t:Finset L):
    ∃n:ℤ,n≠0 ∧ (∀x∈s,∃a:𝓞 E,(a:E)=(n:E)*x) ∧
      (∀x∈t,∃a:𝓞 L,(a:L)=(n:L)*x):=by
  obtain ⟨a,ha,HA⟩:=finite_denominator s
  obtain ⟨b,hb,HB⟩:=finite_denominator t
  refine ⟨a*b,mul_ne_zero ha hb,?_,?_⟩
  · intro x hx
    obtain ⟨e,he⟩:=HA x hx
    refine ⟨(b:𝓞 E)*e,?_⟩
    change (b:E)*(e:E)=_
    rw [he,Int.cast_mul]
    ring
  · intro x hx
    obtain ⟨e,he⟩:=HB x hx
    refine ⟨(a:𝓞 L)*e,?_⟩
    change (a:L)*(e:L)=_
    rw [he,Int.cast_mul]
    ring
/-- Exact base quantities and their required inverses; the finite
denominator is chosen for all of these and both root triples. -/
noncomputable def baseValues (D:Data E L):Fin 7→E:= ![-1/4,D.c,D.s,(-1/4:E)⁻¹,D.c⁻¹,(D.s^3+1/4)⁻¹,(3:E)⁻¹]
theorem norm_guard (D:Data E L):D.s^3+1/4≠0:=by
  intro H
  let j:=algebraMap E L
  have H0:j D.s^3+1/4=0:=by
    simpa only [map_add,map_pow,map_div₀,map_ofNat,map_one,map_zero] using congrArg j H
  have H1:=D5RayActualProduct.cubic_product D.tau D.tau_inj D.tau_root (j D.s)
  rw [H0] at H1
  have hne:∀i,j D.s-D.tau i≠0:=by
    intro i h
    have HH:=D.rho_sq i
    rw [h,mul_zero] at HH
    exact (pow_ne_zero 2 (D.rho_ne i)) HH
  exact (mul_ne_zero (mul_ne_zero (hne 0) (hne 1)) (hne 2)) H1
theorem actual_common_lifts (D:Data E L):
    ∃n:ℤ,n≠0 ∧ ∃(a:Fin 7→𝓞 E)(ta ra:Fin 3→𝓞 L),
      (∀i,(a i:E)=(n:E)*baseValues D i) ∧
      (∀i,(ta i:L)=(n:L)*D.tau i) ∧
      (∀i,(ra i:L)=(n:L)*D.rho i):=by
  classical
  let s:Finset E:=Finset.univ.image (baseValues D)
  let t:Finset L:=(Finset.univ.image D.tau)∪(Finset.univ.image D.rho)
  obtain ⟨n,hn,HS,HT⟩:=two_fields_denominator s t
  have H0:∀i,∃a:𝓞 E,(a:E)=(n:E)*baseValues D i:=fun i=>HS _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have H1:∀i,∃a:𝓞 L,(a:L)=(n:L)*D.tau i:=fun i=>HT _ (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  have H2:∀i,∃a:𝓞 L,(a:L)=(n:L)*D.rho i:=fun i=>HT _ (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
  choose a ha using H0
  choose ta ht using H1
  choose ra hr using H2
  exact ⟨n,hn,a,ta,ra,ha,ht,hr⟩
#print axioms two_fields_denominator
#print axioms norm_guard
#print axioms actual_common_lifts
end D5RayNumberFieldLifts

