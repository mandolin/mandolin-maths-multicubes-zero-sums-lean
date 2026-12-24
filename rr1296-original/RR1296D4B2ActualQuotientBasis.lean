import RR1296D4B2ActualCenteredResidueMat
import Mathlib.Data.ZMod.Basic
namespace RR1296D4B2ActualQuotientBasis
open Module
open scoped BigOperators
variable {O S ι:Type*}[CommRing O][CommRing S][Fintype ι][DecidableEq ι]
variable (q:ℕ)[Fact q.Prime][Algebra (ZMod q) S]
lemma reduced_basis_independent (B:Basis ι ℤ O)(f:O→+*S)(hker:∀ x:O,f x=0↔∃ y:O,x=(q:O)*y):
 LinearIndependent (ZMod q) (fun i=>f (B i)) := by
 rw [Fintype.linearIndependent_iff]
 intro g hg i
 have H:∀ j,∃ a:ℤ,(a:ZMod q)=g j := fun j=>ZMod.intCast_surjective (g j)
 choose a ha using H
 let x:=B.equivFun.symm a
 have hx:f x=0 := by
   unfold x
   rw [Basis.equivFun_symm_apply,map_sum]
   have E (j:ι):f (a j • B j)=g j • f (B j) := by rw [zsmul_eq_mul,map_mul,map_intCast,←ha j,Algebra.smul_def,map_intCast]
   simp_rw [E]
   exact hg
 obtain ⟨y,hy⟩:=(hker x).1 hx
 have E:=congrArg B.equivFun hy
 rw [show x=B.equivFun.symm a from rfl,B.equivFun.apply_symm_apply,show (q:O)*y=(q:ℤ) • y by simp [zsmul_eq_mul],map_smul] at E
 have Ei: a i=(q:ℤ)*(B.equivFun y i) := congrFun E i
 rw [←ha i,Ei,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
lemma reduced_basis_span (B:Basis ι ℤ O)(f:O→+*S)(hf:Function.Surjective f):⊤≤Submodule.span (ZMod q) (Set.range (fun i=>f (B i))) := by
 intro y _
 obtain ⟨x,rfl⟩:=hf y
 rw [←B.equivFun.symm_apply_apply x,Basis.equivFun_symm_apply,map_sum]
 apply Submodule.sum_mem
 intro i _
 have E:f (B.equivFun x i • B i)=((B.equivFun x i:ℤ):ZMod q) • f (B i) := by rw [zsmul_eq_mul,map_mul,map_intCast,Algebra.smul_def,map_intCast]
 rw [E]
 exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
noncomputable def reducedBasis (B:Basis ι ℤ O)(f:O→+*S)(hf:Function.Surjective f)(hker:∀x:O,f x=0↔∃y:O,x=(q:O)*y):Basis ι (ZMod q) S := Basis.mk (reduced_basis_independent q B f hker) (reduced_basis_span q B f hf)
lemma reducedBasis_apply (B:Basis ι ℤ O)(f:O→+*S)(hf:Function.Surjective f)(hker:∀x:O,f x=0↔∃y:O,x=(q:O)*y)(i:ι):reducedBasis q B f hf hker i=f (B i) := Basis.mk_apply _ _ _
#print axioms reducedBasis
#print axioms reducedBasis_apply
end RR1296D4B2ActualQuotientBasis

