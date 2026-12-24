import D6SourceMultiGeneralLowerRead
import D6CleanDenseSpecialization
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6DenseSpecialization AtlasD6ActualFinalPoly MvPolynomial
variable {σ I ι:Type*}[Fintype I][Fintype ι]
noncomputable section
def commonGuard (q:ι→MvPolynomial σ ℚ)(d:I→MvPolynomial σ ℚ):MvPolynomial σ ℚ:=
 (∏i,q i)*(∏j,d j)
theorem commonGuard_ne_zero (q:ι→MvPolynomial σ ℚ)(d:I→MvPolynomial σ ℚ)(v:σ→ℤ)
 (hq:∀i,eval (fun k=>(v k:ℚ)) (q i)=1)(hd:∀j,eval (fun k=>(v k:ℚ)) (d j)=1):
 commonGuard q d≠0:=by
 intro hz
 have h:=congrArg (eval (fun k=>(v k:ℚ))) hz
 simp [commonGuard,map_prod,hq,hd] at h
theorem commonGuard_eval_nonzero (q:ι→MvPolynomial σ ℚ)(d:I→MvPolynomial σ ℚ)(v:σ→ℤ)
 (h:eval (fun k=>(v k:ℚ)) (commonGuard q d)≠0):
 (∀i,eval (fun k=>(v k:ℚ)) (q i)≠0) ∧ (∀j,eval (fun k=>(v k:ℚ)) (d j)≠0):=by
 simp only [commonGuard,map_mul,map_prod,mul_ne_zero_iff] at h
 exact ⟨fun i hi=>h.1 (Finset.prod_eq_zero (Finset.mem_univ i) hi),fun j hj=>h.2 (Finset.prod_eq_zero (Finset.mem_univ j) hj)⟩
theorem multiGuardGrid (p:MvPolynomial σ ℚ)(q:ι→MvPolynomial σ ℚ)(d:I→MvPolynomial σ ℚ)(v:σ→ℤ)
 (hq:∀i,eval (fun k=>(v k:ℚ)) (q i)=1)(hd:∀j,eval (fun k=>(v k:ℚ)) (d j)=1)
 (H:∀x:σ→ℤ,(∀i,eval (fun k=>(x k:ℚ)) (q i)≠0)→(∀j,eval (fun k=>(x k:ℚ)) (d j)≠0)→
  eval (fun k=>(x k:ℚ)) p=0):p=0:=by
 apply guard_grid_zero p (commonGuard q d) (commonGuard_ne_zero q d v hq hd)
 intro x h
 exact H x (commonGuard_eval_nonzero q d x h).1 (commonGuard_eval_nonzero q d x h).2
#print axioms multiGuardGrid
end
end AtlasD6SourceMultiCRT
