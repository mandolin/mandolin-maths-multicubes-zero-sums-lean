import D5RayActualCompositum
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField
namespace D5RaySourceSplittingField
open Polynomial IntermediateField D5RayActualGroup D5RayQuadraticCubicIrred
variable {E Ω:Type*}[Field E][CharZero E][Field Ω][CharZero Ω][Algebra E Ω][IsAlgClosed Ω]
noncomputable def f : E[X]:=X^3+C (1/4:E)
noncomputable def g (c s:E):E[X]:=(X^2-C (c*s))^3-C (c^3/4)
noncomputable def P (c s:E):E[X]:=f*g c s
noncomputable def M (c s:E):IntermediateField E Ω:=adjoin E ((P c s).rootSet Ω)
theorem f_ne:(f:E[X])≠0:=(monic_X_pow_add_C _ (by decide:3≠0)).ne_zero
theorem g_ne (c s:E):g c s≠0:=by
  have H:(g c s).natDegree=6:=by unfold g; compute_degree!
  intro h
  rw [h,natDegree_zero] at H
  contradiction
theorem P_ne (c s:E):P c s≠0:=mul_ne_zero f_ne (g_ne c s)
noncomputable instance actual_splitting (c s:E):IsSplittingField E (M (Ω:=Ω) c s) (P c s):=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((P c s).map (algebraMap E Ω)))
noncomputable instance actual_normal (c s:E):Normal E (M (Ω:=Ω) c s):=Normal.of_isSplittingField (P c s)
theorem tau_mem (c s:E)(x:Ω)(hx:x^3= -1/4):x∈M (Ω:=Ω) c s:=by
  apply subset_adjoin
  apply (mem_rootSet).2
  refine ⟨P_ne c s,?_⟩
  simp [P,f,g,aeval_def,eval₂_mul,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,map_div₀,map_ofNat,hx]
  left
  ring
theorem rho_mem (c s:E)(τ ρ:Ω)(ht:τ^3= -1/4)
    (hρ:ρ^2=(algebraMap E Ω c)*(algebraMap E Ω s-τ)):
    ρ∈M (Ω:=Ω) c s:=by
  apply subset_adjoin
  apply (mem_rootSet).2
  refine ⟨P_ne c s,?_⟩
  have H:ρ^2-(algebraMap E Ω c)*(algebraMap E Ω s)= -(algebraMap E Ω c)*τ:=by rw [hρ];ring
  have HH:((-(algebraMap E Ω c))*τ)^3=(algebraMap E Ω c)^3/4:=by rw [mul_pow,ht];ring
  simp only [P,f,g,aeval_def,eval₂_mul,eval₂_add,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_div₀,map_ofNat,map_mul,map_pow]
  rw [H,HH,sub_self,mul_zero]
/-- Three cubic roots in the algebraically closed ambient field followed
by the square roots of the actual three linear values. Both families
belong to the *same* explicitly defined splitting field M. -/
theorem actual_roots (c s:E):
    ∃(τ ρ:Fin 3→M (Ω:=Ω) c s),Function.Injective τ ∧
      (∀i,(τ i)^3= -1/4) ∧
      (∀i,(ρ i)^2=(algebraMap E (M (Ω:=Ω) c s) c)*
        (algebraMap E (M (Ω:=Ω) c s) s-τ i)):=by
  let Q:E[X]:=X^3-C (-1/4:E)
  have Qne:Q≠0:=(monic_X_pow_sub_C _ (by decide:3≠0)).ne_zero
  have Qsep:Q.Separable:=separable_X_pow_sub_C (-1/4:E) (n:=3) (by norm_num) (by norm_num)
  have Qdeg:Q.natDegree=3:=by unfold Q;compute_degree!
  have Qcard:Fintype.card (Q.rootSet Ω)=3:=(card_rootSet_eq_natDegree Qsep (IsAlgClosed.splits (Q.map (algebraMap E Ω)))).trans Qdeg
  let e:Fin 3 ≃ Q.rootSet Ω := (Fintype.equivFinOfCardEq Qcard).symm
  let τ0:Fin 3→Ω:=fun i=>e i
  have Hτ:∀i,(τ0 i)^3= -1/4:=by
    intro i
    have H:aeval (τ0 i) Q=0:=(mem_rootSet.mp (e i).2).2
    simp [Q,aeval_def,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,map_neg,map_div₀,map_ofNat,sub_eq_zero] at H
    exact H
  have hρ:∀i:Fin 3,∃ρ:Ω,ρ^2=(algebraMap E Ω c)*(algebraMap E Ω s-τ0 i):=fun i=>IsAlgClosed.exists_pow_nat_eq _ (by decide:0<2)
  choose ρ0 Hρ using hρ
  let τ:Fin 3→M (Ω:=Ω) c s:=fun i=>⟨τ0 i,tau_mem c s _ (Hτ i)⟩
  let ρ:Fin 3→M (Ω:=Ω) c s:=fun i=>⟨ρ0 i,rho_mem c s _ _ (Hτ i) (Hρ i)⟩
  refine ⟨τ,ρ,?_,?_,?_⟩
  · intro i j h
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun x:M (Ω:=Ω) c s=>(x:Ω)) h
  · intro i
    apply Subtype.ext
    exact Hτ i
  · intro i
    apply Subtype.ext
    exact Hρ i
#print axioms f_ne
#print axioms g_ne
#print axioms P_ne
#print axioms actual_splitting
#print axioms actual_normal
#print axioms tau_mem
#print axioms rho_mem
#print axioms actual_roots
end D5RaySourceSplittingField

