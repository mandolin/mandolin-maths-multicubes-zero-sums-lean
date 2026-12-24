import RR1296D4B2ActualDegreeOneTrace
namespace RR1296D4B2ActualExplicitDegreeOne
open scoped BigOperators
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
noncomputable def quadIdem (T : R) (a : K) : R := algebraMap K R ((2*a)⁻¹)*(T+algebraMap K R a)
noncomputable def cubIdem (U : R) (a : K) : R := algebraMap K R ((3*a^2)⁻¹)*(U^2+algebraMap K R a*U+algebraMap K R (a^2))
theorem quad_kill (T : R) (a : K) (hT : T^2=algebraMap K R (a^2)) :
    T*quadIdem T a=algebraMap K R a*quadIdem T a := by
  unfold quadIdem
  rw [map_pow] at hT
  linear_combination algebraMap K R ((2*a)⁻¹)*hT
theorem cub_kill (U : R) (a : K) (hU : U^3=algebraMap K R (a^3)) :
    U*cubIdem U a=algebraMap K R a*cubIdem U a := by
  unfold cubIdem
  rw [map_pow] at hU
  rw [map_pow]
  linear_combination algebraMap K R ((3*a^2)⁻¹)*hU
theorem quad_eval_one (T : R) (a : K) (ev : R→ₐ[K]K) (ha : (2:K)*a≠0) (hT:ev T=a) :
    ev (quadIdem T a)=1 := by
  simp only [quadIdem,map_mul,map_add,AlgHom.commutes,hT]
  change (2*a)⁻¹*(a+a)=1
  rw [show a+a=2*a by ring,inv_mul_cancel₀ ha]
theorem cub_eval_one (U : R) (a : K) (ev : R→ₐ[K]K) (ha : (3:K)*a^2≠0) (hU:ev U=a) :
    ev (cubIdem U a)=1 := by
  simp only [cubIdem,map_mul,map_add,map_pow,AlgHom.commutes,hU]
  change (3*a^2)⁻¹*(a^2+a*a+a^2)=1
  rw [show a^2+a*a+a^2=3*a^2 by ring,inv_mul_cancel₀ ha]
noncomputable def eps (U J : R) (T : Fin 4→R) (u i : K) (t : Fin 4→K) : R :=
  cubIdem U u*quadIdem J i*∏ j,quadIdem (T j) (t j)
theorem eps_same_root_eval (U J : R) (T : Fin 4→R) (u i : K) (t : Fin 4→K)
    (ev : R→ₐ[K]K) (hu:ev U=u) (hi:ev J=i) (ht:∀ j,ev (T j)=t j)
    (h3:(3:K)*u^2≠0) (h2:(2:K)*i≠0) (ht2:∀ j,(2:K)*t j≠0) :
    ev (eps U J T u i t)=1 := by
  unfold eps
  simp only [map_mul,map_prod,cub_eval_one U u ev h3 hu,quad_eval_one J i ev h2 hi,one_mul]
  simp_rw [fun j=>quad_eval_one (T j) (t j) ev (ht2 j) (ht j)]
  simp
theorem eps_u (U J : R) (T : Fin 4→R) (u i : K) (t : Fin 4→K) (hU:U^3=algebraMap K R (u^3)) :
    U*eps U J T u i t=algebraMap K R u*eps U J T u i t := by
  unfold eps
  rw [←mul_assoc,←mul_assoc,cub_kill U u hU]
  ring
theorem eps_i (U J : R) (T : Fin 4→R) (u i : K) (t : Fin 4→K) (hJ:J^2=algebraMap K R (i^2)) :
    J*eps U J T u i t=algebraMap K R i*eps U J T u i t := by
  unfold eps
  rw [show J*(cubIdem U u*quadIdem J i*∏ j,quadIdem (T j) (t j))=cubIdem U u*(J*quadIdem J i)*∏ j,quadIdem (T j) (t j) by ring,quad_kill J i hJ]
  ring
theorem eps_t (U J : R) (T : Fin 4→R) (u i : K) (t : Fin 4→K) (j : Fin 4) (hT:(T j)^2=algebraMap K R ((t j)^2)) :
    T j*eps U J T u i t=algebraMap K R (t j)*eps U J T u i t := by
  classical
  unfold eps
  rw [←Finset.mul_prod_erase Finset.univ (fun j=>quadIdem (T j) (t j)) (Finset.mem_univ j)]
  rw [show T j*(cubIdem U u*quadIdem J i*(quadIdem (T j) (t j)*∏ a ∈ Finset.univ.erase j,quadIdem (T a) (t a)))=
     cubIdem U u*quadIdem J i*(T j*quadIdem (T j) (t j))*∏ a∈Finset.univ.erase j,quadIdem (T a) (t a) by ring,quad_kill _ _ hT]
  ring
#print axioms eps_same_root_eval
#print axioms eps_u
#print axioms eps_i
#print axioms eps_t
end RR1296D4B2ActualExplicitDegreeOne



