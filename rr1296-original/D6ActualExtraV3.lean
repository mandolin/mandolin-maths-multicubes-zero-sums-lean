import D6ActualNewton81
set_option linter.all false
namespace D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K : Type*} [Field K]
theorem momAt_third (R : K) (f : Fact K) (n : Nat) :
    momAt R f (n+3)=f.c*momAt R f (n+2)-R*f.B*momAt R f (n+1)+R*f.a*momAt R f n := by
  cases n with
  | zero => norm_num [momAt,momentState]
  | succ n =>
    cases n with
    | zero => norm_num [momAt,momentState] <;> ring
    | succ n =>
      simp only [momAt,show n+2+3 ≠ 0 by omega,show n+2+3 ≠ 1 by omega,show n+2+2 ≠ 0 by omega,
        show n+2+2 ≠ 1 by omega,show n+2+1 ≠ 0 by omega,show n+2+1 ≠ 1 by omega,
        show n+2 ≠ 0 by omega,show n+2 ≠ 1 by omega,if_false]
      simp only [show n+2+3-2=n+3 by omega,show n+2+2-2=n+2 by omega,
        show n+2+1-2=n+1 by omega,Nat.add_sub_cancel]
      rfl
def shAt (j : Fin 4) (e : Nat) : Fin 4→Nat := fun i => if i=j then e else 0
theorem physical_extra_v3_recurrence (R : K) (fs : Fin 4→Fact K) (j : Fin 4) (n : Nat) :
    physicalExtraShift R fs (shAt j 3) n =
      (fs j).c * physicalExtraShift R fs (shAt j 2) n -
      R*(fs j).B * physicalExtraShift R fs (shAt j 1) n +
      R*(fs j).a * physicalExtraShift R fs (shAt j 0) n := by
  unfold physicalExtraShift
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hp (e : Nat) : (∏ k : Fin 4, momAt R (fs k) (i.val+shAt j e k)) =
      momAt R (fs j) (i.val+e)*(∏ k ∈ Finset.univ.erase j,momAt R (fs k) i.val) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (by simp : j∈ (Finset.univ : Finset (Fin 4)))]
    simp only [shAt,if_pos rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [if_neg (Finset.ne_of_mem_erase hk),Nat.add_zero]
  rw [hp,hp,hp,hp,momAt_third]
  simp only [Nat.add_zero]
  ring
#print axioms physical_extra_v3_recurrence
end D6ActualJbase


