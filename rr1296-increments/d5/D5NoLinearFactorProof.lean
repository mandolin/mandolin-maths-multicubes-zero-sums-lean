import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
namespace D5NoPlaneDimension
open scoped BigOperators
open Module Submodule
variable {K : Type*} [Field K] [Infinite K]
abbrev V (K : Type*) := Fin 5 → K

def C (x:V K) : K := ∑ i, (x i)^3
def T (x y z:V K) : K := ∑ i, x i*y i*z i

theorem polarization (x y z : V K) :
    C (x+y+z)-C (x+y)-C (x+z)-C (y+z)+C x+C y+C z = 6*T x y z := by
  simp only [C,T,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.add_apply]
  ring

/-- Choose one vector of W having every active coordinate nonzero.
    At each step choose a new active witness v, then x+t*v; there
    are only finitely many bad t, over any infinite field. -/
theorem active_vector (W : Submodule K (V K)) :
    ∃ x∈W,∀ i, x i=0 → ∀ y∈W,y i=0 := by
  classical
  let A : Finset (Fin 5) := Finset.univ.filter (fun i=>∃ y∈W,y i≠0)
  have H (s : Finset (Fin 5)) (hs:s⊆A) : ∃ x∈W,∀i∈s,x i≠0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,W.zero_mem,by simp⟩
    | @insert i s hi ih =>
      have hiA : i∈A := hs (Finset.mem_insert_self _ _)
      obtain ⟨v,hv,hvi⟩ := (Finset.mem_filter.mp hiA).2
      obtain ⟨x,hx,hxs⟩ := ih (fun j hj=>hs (Finset.mem_insert_of_mem hj))
      let bad := (insert i s).image (fun j=> -(x j)/(v j))
      obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset bad
      refine ⟨x+t•v,W.add_mem hx (W.smul_mem t hv),?_⟩
      intro j hj
      change x j+t*v j≠0
      by_cases hc : v j=0
      · have hji:j≠i := by
          intro Hji
          subst j
          exact hvi hc
        have hjs : j∈s := (Finset.mem_insert.mp hj).resolve_left hji
        simpa [hc] using hxs j hjs
      · intro H0
        have Hroot : t= -(x j)/(v j) := (eq_div_iff hc).2 (by
          calc
            t*v j = t*v j+(x j+-x j) := by rw [add_neg_cancel,add_zero]
            _ = (x j+t*v j)+ -x j := by ac_rfl
            _ = -x j := by rw [H0,zero_add])
        apply ht
        exact Finset.mem_image.mpr ⟨j,hj,Hroot.symm⟩
  obtain ⟨x,hx,hA⟩ := H A (fun _ h=>h)
  refine ⟨x,hx,?_⟩
  intro i hi y hy
  by_contra H0
  exact hA i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨y,hy,H0⟩⟩) hi

/-- Diagonal pairing associated with the chosen active vector. -/
def diagB (x:V K) : LinearMap.BilinForm K (V K) :=
  LinearMap.mk₂ K (T x)
    (by intro a b z; simp only [T,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.add_apply];ring)
    (by intro c a z; simp only [T,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.smul_apply,smul_eq_mul];ring)
    (by intro a b z; simp only [T,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.add_apply];ring)
    (by intro c a z; simp only [T,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.smul_apply,smul_eq_mul];ring)

theorem diagB_apply (x y z:V K) : diagB x y z=T x y z := rfl

theorem ker_coord (x y:V K) (h:y∈LinearMap.ker (diagB x)) (i:Fin 5) :
    x i*y i=0 := by
  classical
  have H := LinearMap.congr_fun (LinearMap.mem_ker.mp h) (Pi.single i (1:K))
  change diagB x y (Pi.single i (1:K))=0 at H
  rw [diagB_apply,T] at H
  rw [Finset.sum_eq_single i] at H
  · simpa [Pi.single_apply] using H
  · intro j _ hji
    simp [Pi.single_apply,hji]
  · simp

/-- Fully formal actual no-plane result. No need to construct a
    varying active-support subspace: the general orthogonal rank
    theorem includes W∩ker B, and the chosen x makes that intersection
    exactly zero. -/
theorem no_plane_dim (W : Submodule K (V K)) (h6:(6:K)≠0)
    (hC:∀x∈W,C x=0) :
    Module.finrank K W≤2 := by
  obtain ⟨x,hx,hactive⟩ := active_vector W
  have htri (y z:V K) (hy:y∈W) (hz:z∈W) : T x y z=0 := by
    have H := polarization x y z
    rw [hC _ (W.add_mem (W.add_mem hx hy) hz),hC _ (W.add_mem hx hy),
      hC _ (W.add_mem hx hz),hC _ (W.add_mem hy hz),hC _ hx,hC _ hy,hC _ hz] at H
    have H' : (6:K)*T x y z=0 := by simpa using H.symm
    exact (mul_eq_zero.mp H').resolve_left h6
  have horth : W≤(diagB x).orthogonal W := by
    intro z hz
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro y hy
    change diagB x y z = 0
    rw [diagB_apply]
    exact htri y z hy hz
  have hk : W ⊓ LinearMap.ker (diagB x)=⊥ := by
    apply (Submodule.eq_bot_iff _).2
    intro y hy
    funext i
    change y i=0
    by_cases hxi:x i=0
    · exact hactive i hxi y hy.1
    · exact (mul_eq_zero.mp (ker_coord x y hy.2 i)).resolve_left hxi
  have hr := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B:=diagB x) W
  rw [hk,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card] at hr
  have le := Submodule.finrank_mono horth
  have hc : Fintype.card (Fin 5)=5 := Fintype.card_fin 5
  omega

#print axioms polarization
#print axioms active_vector
#print axioms diagB_apply
#print axioms ker_coord
#print axioms no_plane_dim
end D5NoPlaneDimension
namespace D5NoLinearFactor
open D5NoPlaneDimension
open scoped BigOperators
variable {K:Type*} [Field K] [Infinite K]

theorem no_two_linear_common_zero (L M : V K→ₗ[K] K) (h6:(6:K)≠0) :
    ¬∀x:V K,L x=0→M x=0→C x=0 := by
  intro h
  let f : V K→ₗ[K] K×K := L.prod M
  have Hker : ∀x∈LinearMap.ker f,C x=0 := by
    intro x hx
    have H:=LinearMap.mem_ker.mp hx
    change (L x,M x)=(0,0) at H
    exact h x (congrArg Prod.fst H) (congrArg Prod.snd H)
  have hd:=no_plane_dim (LinearMap.ker f) h6 Hker
  have hr : Module.finrank K f.range≤2 := by
    have := Submodule.finrank_le f.range
    simpa [Module.finrank_prod] using this
  have hdim:=LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  omega

/-- A hyperplane restriction of the actual diagonal cubic cannot
    factor with a nonzero linear factor: its zero set would contain the
    common kernel of two linear forms, of dimension at least three. -/
theorem no_linear_factor_on_hyperplane (L M : V K→ₗ[K] K) (Q:V K→K)
    (h6:(6:K)≠0) :
    ¬∀x:V K,L x=0→C x=M x*Q x := by
  intro h
  apply no_two_linear_common_zero L M h6
  intro x hx hy
  rw [h x hx,hy,zero_mul]

def quad (P x:V K):K := T P x x

theorem quad_single (P:V K) (i:Fin 5) :
    quad P (Pi.single i (1:K))=P i := by
  classical
  rw [quad,T,Finset.sum_eq_single i]
  · simp [Pi.single_apply]
  · intro j _ hj
    simp [Pi.single_apply,hj]
  · simp

theorem T_single_distinct (P:V K) (i j:Fin 5) (hij:i≠j) :
    T P (Pi.single i (1:K)) (Pi.single j (1:K))=0 := by
  classical
  rw [T]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases h:k=i
  · subst k
    simp [Pi.single_apply,hij]
  · simp [Pi.single_apply,h]

theorem quad_add (P x y:V K) :
    quad P (x+y)=quad P x+quad P y+2*T P x y := by
  simp only [quad,T,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.add_apply]
  ring

theorem quad_not_product_of_linears (P:V K) (i j k:Fin 5)
    (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (hi:P i≠0) (hj:P j≠0) (hk:P k≠0) (h2:(2:K)≠0)
    (L M:V K→ₗ[K]K) :
    ¬∀x:V K,quad P x=L x*M x := by
  intro h
  let e : Fin 5→V K := fun a=>Pi.single a (1:K)
  have d : ∀a,L (e a)*M (e a)=P a := by
    intro a
    rw [←h]
    exact quad_single P a
  have off : ∀a b,a≠b→ L (e a)*M (e b)+L (e b)*M (e a)=0 := by
    intro a b hab
    have H:=quad_add P (e a) (e b)
    have H0:T P (e a) (e b)=0 := T_single_distinct P a b hab
    rw [h,h,h,H0,mul_zero,add_zero,map_add,map_add] at H
    calc
      _ = (L (e a)+L (e b))*(M (e a)+M (e b)) -
            (L (e a)*M (e a)+L (e b)*M (e b)) := by ring
      _ = 0 := by rw [H,sub_self]
  have li : L (e i)≠0 := fun h0=>hi (by rw [←d i,h0,zero_mul])
  have mi : M (e i)≠0 := fun h0=>hi (by rw [←d i,h0,mul_zero])
  have mj : M (e j)≠0 := fun h0=>hj (by rw [←d j,h0,mul_zero])
  have lk : L (e k)≠0 := fun h0=>hk (by rw [←d k,h0,zero_mul])
  have A:=off i j hij
  have B:=off j k hjk
  have D:=off i k hik
  have E : 2*L (e k)*M (e i)*M (e j) =
      (L (e i)*M (e k)+L (e k)*M (e i))*M (e j) -
      (L (e i)*M (e j)+L (e j)*M (e i))*M (e k) +
      (L (e j)*M (e k)+L (e k)*M (e j))*M (e i) := by ring
  rw [A,B,D] at E
  simp only [zero_mul,sub_self,zero_add] at E
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 lk) mi) mj) E

theorem quad_sub_scaled (P x v:V K)(a:K) :
    quad P (x-a•v)=quad P x-2*a*T P v x+a^2*quad P v := by
  simp only [quad,T,Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Rank at least three of the actual diagonal quadratic implies it
    cannot vanish identically on a nonzero linear hyperplane. The proof
    exhibits the linear quotient if such vanishing were to hold. -/
theorem quad_nonzero_on_ker (P:V K)(i j k:Fin 5)
    (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (hi:P i≠0) (hj:P j≠0) (hk:P k≠0) (h2:(2:K)≠0)
    (L:V K→ₗ[K]K) (v:V K) (hv:L v=1) :
    ∃x:V K,L x=0∧quad P x≠0 := by
  by_contra! h
  let M : V K→ₗ[K]K := (2:K)•(diagB P v) - (quad P v)•L
  apply quad_not_product_of_linears P i j k hij hik hjk hi hj hk h2 L M
  intro x
  have hx:L (x-L x•v)=0 := by simp [hv]
  have H0:=h (x-L x•v) hx
  have H:=quad_sub_scaled P x v (L x)
  calc
    _ = (quad P x-2*L x*T P v x+(L x)^2*quad P v) + L x*(2*T P v x-L x*quad P v) := by ring
    _ = L x*(2*T P v x-L x*quad P v) := by rw [←H,H0,zero_add]
    _ = L x*M x := by
      simp [M,diagB_apply,smul_eq_mul,mul_comm]

#print axioms no_two_linear_common_zero
#print axioms no_linear_factor_on_hyperplane
#print axioms quad_not_product_of_linears
#print axioms quad_nonzero_on_ker
end D5NoLinearFactor
