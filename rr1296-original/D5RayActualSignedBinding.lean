import D5RayFiberOrbit
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Algebra.Polynomial.Roots
import D5NormCoeffExact
namespace D5RayActualSignedBinding
open Polynomial D5RaySigned D5RayOrbit
variable {K:Type*}[Field K][CharZero K]
/-- The actual three Char0 cubic roots form a complete distinct root
list. No abstract permutation hypothesis to enumerate automorphisms. -/
theorem cubic_complete (τ:Fin 3→K)(hτ:Function.Injective τ)
    (hroot:∀i,(τ i)^3= -1/4)(x:K)(hx:x^3= -1/4):
    ∃ i,x=τ i:=by
  classical
  let P:K[X]:=X^3+C (1/4:K)
  have hm:P.Monic:=by unfold P; exact monic_X_pow_add_C _ (by decide)
  have hP:P≠0:=hm.ne_zero
  have hd:P.natDegree=3:=by unfold P; compute_degree!
  have hmem:∀i,τ i∈P.roots:=by
    intro i
    apply (mem_roots hP).2
    change eval _ _=0
    simp [P,hroot i,div_eq_mul_inv]
  have hxmem:x∈P.roots:=by
    apply (mem_roots hP).2
    change eval _ _=0
    simp [P,hx,div_eq_mul_inv]
  by_contra! H
  let S:Finset K:=insert x (Finset.univ.image τ)
  have Hsub:S⊆P.roots.toFinset:=by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact Multiset.mem_toFinset.mpr hxmem
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
      exact Multiset.mem_toFinset.mpr (hmem i)
  have hnot:x∉Finset.univ.image τ:=by
    intro E
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp E
    exact H i hi.symm
  have hcard:S.card=4:=by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem hnot,Finset.card_image_of_injective _ hτ,Finset.card_univ]
    decide
  have hle:=Finset.card_le_card Hsub
  have hle2:=Multiset.toFinset_card_le (m:=P.roots)
  have hle3:=card_roots' P
  omega
variable {E:Type*}[Field E][Algebra E K]
/-- Every actual E-automorphism permutes the three roots. The theorem
uses degree 3 and injectivity, rather than assuming a chosen permutation. -/
theorem actual_pos_exists (τ:Fin 3→K)(hτ:Function.Injective τ)
    (hroot:∀i,(τ i)^3= -1/4)(g:K≃ₐ[E] K):
    ∃ p:Fin 3→Fin 3,Function.Injective p∧∀i,g (τ i)=τ (p i):=by
  have H(i:Fin 3):∃j,g (τ i)=τ j:=by
    apply cubic_complete τ hτ hroot
    rw [←map_pow,hroot]; simp only [map_div₀,map_neg,map_one,map_ofNat]
  choose p hp using H
  refine ⟨p,?_,hp⟩
  intro i j E
  apply hτ
  apply g.injective
  rw [hp i,hp j,E]
/-- The square root action on a fixed actual root position is necessarily
a sign. The sign vector is uniquely determined because all roots rho_i
are nonzero in characteristic zero. -/
theorem actual_sign_exists (τ ρ:Fin 3→K)(c s:E)(hc:c≠0)
    (hρ:∀i,(ρ i)^2=(algebraMap E K c)*(algebraMap E K s-τ i))
    (hn:∀i,ρ i≠0)(g:K≃ₐ[E] K)(p:Fin 3→Fin 3)(hp:∀i,g (τ i)=τ (p i)):
    ∃ e:Fin 3→Bool,∀ i,g (ρ i)=signedValue ρ (p i) (e i):=by
  have H(i:Fin 3):(g (ρ i))^2=(ρ (p i))^2:=by
    rw [←map_pow,hρ,hρ,map_mul,map_sub,AlgEquiv.commutes,AlgEquiv.commutes,hp]
  have J(i:Fin 3):∃ b:Bool,g (ρ i)=signedValue ρ (p i) b:=by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (H i) with E|E
    · exact ⟨false,E⟩
    · exact ⟨true,E⟩
  choose e he using J
  exact ⟨e,he⟩
/-- The product of the actual square roots is fixed over E.
    For the corresponding physical signs that is exactly even parity. -/
theorem actual_even (ρ:Fin 3→K)(hn:∀i,ρ i≠0)(g:K≃ₐ[E] K)
    (p:Fin 3→Fin 3)(hp:Function.Injective p)(e:Fin 3→Bool)
    (he:∀i,g (ρ i)=signedValue ρ (p i) (e i))
    (hprod:g (ρ 0*ρ 1*ρ 2)=ρ 0*ρ 1*ρ 2):
    Bool.xor (Bool.xor (e 0) (e 1)) (e 2)=false:=by
  have hp' :∀i j,p i=p j→i=j:=fun i j h=>hp h
  have Hperm:ρ (p 0)*ρ (p 1)*ρ (p 2)=ρ 0*ρ 1*ρ 2:=by
    have E:∀ (p:Fin 3→Fin 3),(∀i j,p i=p j→i=j)→
      (p 0=0∧p 1=1∧p 2=2)∨(p 0=0∧p 1=2∧p 2=1)∨
      (p 0=1∧p 1=0∧p 2=2)∨(p 0=1∧p 1=2∧p 2=0)∨
      (p 0=2∧p 1=0∧p 2=1)∨(p 0=2∧p 1=1∧p 2=0):=by decide
    rcases E p hp' with h|h|h|h|h|h
    all_goals rw [h.1,h.2.1,h.2.2] <;> ring
  rw [map_mul,map_mul,he,he,he] at hprod
  have hN:ρ 0*ρ 1*ρ 2≠0:=mul_ne_zero (mul_ne_zero (hn 0) (hn 1)) (hn 2)
  cases h0:e 0 <;> cases h1:e 1 <;> cases h2:e 2 <;>
    simp [signedValue,h0,h1,h2,mul_neg,neg_mul,Hperm] at hprod ⊢
  all_goals have E:ρ 0*ρ 1*ρ 2=0:=by linear_combination -hprod/2
  all_goals exact False.elim (hN E)
/-- Actual signed action realizable by the previously checked 24-entry
table, from the same roots and product. -/
theorem actual_signed_exists (τ ρ:Fin 3→K)(hτ:Function.Injective τ)
    (hroot:∀i,(τ i)^3= -1/4)(c s:E)(hc:c≠0)
    (hρ:∀i,(ρ i)^2=(algebraMap E K c)*(algebraMap E K s-τ i))
    (hn:∀i,ρ i≠0)(g:K≃ₐ[E] K)
    (hprod:g (ρ 0*ρ 1*ρ 2)=ρ 0*ρ 1*ρ 2):
    ∃ k:G,∀ i,g (τ i)=τ (pos k i)∧g (ρ i)=signedValue ρ (pos k i) (sign k i):=by
  obtain ⟨p,hp,Hp⟩:=actual_pos_exists τ hτ hroot g
  obtain ⟨e,He⟩:=actual_sign_exists τ ρ c s hc hρ hn g p Hp
  have HE:=actual_even ρ hn g p hp e He hprod
  obtain ⟨k,hk⟩:=physical_complete p e (fun i j h=>hp h) HE
  exact ⟨k,fun i=>⟨by rw [(hk i).1];exact Hp i,by rw [(hk i).1,(hk i).2];exact He i⟩⟩
#print axioms cubic_complete
#print axioms actual_pos_exists
#print axioms actual_sign_exists
#print axioms actual_even
#print axioms actual_signed_exists
end D5RayActualSignedBinding



