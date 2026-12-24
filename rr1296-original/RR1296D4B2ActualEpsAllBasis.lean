import RR1296D4B2ActualExplicitDegreeOne
namespace RR1296D4B2ActualEpsAllBasis
open RR1296D4B2ActualExplicitDegreeOne
open scoped BigOperators
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
variable (E:R) (ev:R→ₐ[K]K)
def eigen (x:R) : Prop := x*E=algebraMap K R (ev x)*E
lemma eigen_one : eigen E ev 1 := by simp [eigen]
lemma eigen_mul (x y:R) (hx:eigen E ev x) (hy:eigen E ev y) : eigen E ev (x*y) := by
  unfold eigen at *
  rw [map_mul,map_mul, mul_assoc x y E,hy,←mul_assoc x _ E,mul_comm x _,mul_assoc,hx]
  ring
lemma eigen_pow (x:R) (h:eigen E ev x) (n:Nat) : eigen E ev (x^n) := by
  induction n with
  | zero=>simpa using eigen_one E ev
  | succ n ih=>rw [pow_succ]; exact eigen_mul E ev _ _ ih h
lemma eigen_prod {ι:Type*} (s:Finset ι) (x:ι→R) (h:∀ i∈s,eigen E ev (x i)) : eigen E ev (∏ i∈s,x i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using eigen_one E ev
  | insert i s hi ih=>rw [Finset.prod_insert hi]; exact eigen_mul E ev _ _ (h i (Finset.mem_insert_self i s)) (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
lemma eigen_scale (a:K) (x:R) (h:eigen E ev x) : eigen E ev (algebraMap K R a*x) := by
  unfold eigen at *
  rw [map_mul,AlgHom.commutes,map_mul,mul_assoc,h,mul_assoc]
  rfl
lemma eigen_sum {ι:Type*} [Fintype ι] (x:ι→R) (h:∀ i,eigen E ev (x i)) : eigen E ev (∑ i,x i) := by
  unfold eigen at *
  simp only [map_sum,Finset.sum_mul,h]
def actualOldMon (U J : R) (T : Fin 4→R) (m : Fin 16) (l : Fin 6) : R :=
  U^(l.val%3)*J^(l.val/3)*∏ j : Fin 4,T j^(if m.val.testBit j.val then 1 else 0)
theorem actual_all_old_basis_eigen (U J:R) (T:Fin 4→R) (hU:eigen E ev U) (hJ:eigen E ev J) (hT:∀ j,eigen E ev (T j)) (m : Fin 16) (l:Fin 6) :
    eigen E ev (actualOldMon U J T m l) := by
  unfold actualOldMon
  apply eigen_mul E ev
  · exact eigen_mul E ev _ _ (eigen_pow E ev U hU _) (eigen_pow E ev J hJ _)
  · exact eigen_prod E ev _ _ (fun j _=>eigen_pow E ev _ (hT j) _)
theorem actual_all_old_coeff_eigen (U J:R) (T:Fin 4→R) (hU:eigen E ev U) (hJ:eigen E ev J) (hT:∀ j,eigen E ev (T j)) (a:Fin 16→Fin 6→K) :
    eigen E ev (∑ m:Fin 16,∑ l:Fin 6,algebraMap K R (a m l)*actualOldMon U J T m l) := by
  apply eigen_sum E ev
  intro m
  apply eigen_sum E ev
  intro l
  exact eigen_scale E ev _ _ (actual_all_old_basis_eigen E ev U J T hU hJ hT m l)
theorem actual_idempotent_from_old_eigen (evE:ev E=1) (h:eigen E ev E) : E^2=E := by
  unfold eigen at h
  rw [evE,map_one,one_mul] at h
  simpa [pow_two] using h
#print axioms actual_all_old_coeff_eigen
#print axioms actual_idempotent_from_old_eigen
end RR1296D4B2ActualEpsAllBasis
