import RR1296D4B2ActualResidueChiBinding
import RR1296D4B2ActualAdjResidue
import RR1296D4B2ActualSameQIdealKernel
namespace RR1296D4B2ActualResidueAdjScale
open Module Matrix RR1296D4B2ActualAdjResidue RR1296D4B2ActualResidueChiBinding RR1296D4B2ActualSameQIdealKernel
variable {K S:Type*}[Field K][CommRing S][Algebra K S]
noncomputable def residueMat (B:Basis (Fin 16×Fin 6) K S)(β:S):Matrix (Fin 16×Fin 6) (Fin 16×Fin 6) K:=LinearMap.toMatrix B B (Algebra.lmul K S β)
lemma residueMat_action (B:Basis (Fin 16×Fin 6) K S)(β x:S):residueMat B β *ᵥ B.equivFun x=B.equivFun (β*x) := by
 simpa [residueMat,←Basis.equivFun_apply] using LinearMap.toMatrix_mulVec_repr B B (Algebra.lmul K S β) x
lemma residueMat_adj_scale (B:Basis (Fin 16×Fin 6) K S)(β E:S)(ev:S→ₐ[K]K)
 (hE:ev E=1)(heig:∀ z:S,z*E=algebraMap K S (ev z)*E)(hrange:∀ z:S,ev z=0↔∃ y:S,z=β*y)(h6:(6:K)≠0):
 ∃ c:K,c≠0 ∧ (residueMat B β).adjugate *ᵥ B.equivFun 1=B.equivFun (algebraMap K S c*E) := by
 let M:=residueMat B β
 let P:((Fin 16×Fin 6)→K)→ₗ[K]K := ev.toLinearMap.comp B.equivFun.symm.toLinearMap
 let C:((Fin 16×Fin 6)→K)→ₗ[K]K := (residueChi B).comp B.equivFun.symm.toLinearMap
 obtain ⟨hBE,hker⟩:=actual_beta_kernel_span β E ev hE heig hrange
 have hβ:ev β=0 := (hrange β).2 ⟨1,by simp⟩
 have hphi (x:(Fin 16×Fin 6)→K):P (M*ᵥx)=0 := by
   obtain ⟨y,rfl⟩:=B.equivFun.surjective x
   change P (residueMat B β *ᵥ B.equivFun y)=0
   rw [residueMat_action]
   change ev (B.equivFun.symm (B.equivFun (β*y)))=0
   simp [map_mul,hβ]
 have hker' (x:(Fin 16×Fin 6)→K)(hx:M*ᵥx=0):∃ c:K,x=c • B.equivFun E := by
   obtain ⟨y,rfl⟩:=B.equivFun.surjective x
   change residueMat B β *ᵥ B.equivFun y=0 at hx
   rw [residueMat_action,←map_zero B.equivFun] at hx
   obtain ⟨c,hc⟩:=hker y (B.equivFun.injective hx)
   refine ⟨c,?_⟩
   rw [hc,←Algebra.smul_def,map_smul]
 have hd:M.det=0 := by
   apply (Matrix.exists_mulVec_eq_zero_iff).1
   refine ⟨B.equivFun E,?_,?_⟩
   · intro h;have E0:B.equivFun E=B.equivFun 0:=by simpa using h
     have h0:=B.equivFun.injective E0
     simp [h0] at hE
   · change residueMat B β *ᵥ B.equivFun E=0
     rw [residueMat_action,hBE,map_zero]
 have hb:P (B.equivFun 1)=1 := by change ev (B.equivFun.symm (B.equivFun 1))=1; simp
 have hpE:P (B.equivFun E)=1 := by change ev (B.equivFun.symm (B.equivFun E))=1; simpa using hE
 have hcE:C (B.equivFun E)≠0 := by change residueChi B (B.equivFun.symm (B.equivFun E))≠0;simpa using residueChi_eigen B ev E hE heig h6
 obtain ⟨c,hc,hcM,_⟩:=adjugate_one_nonzero_degree_one M (B.equivFun 1) (B.equivFun E) P C hd hphi hb hpE hker' hcE
 refine ⟨c,hc,?_⟩
 rw [hcM,←Algebra.smul_def,map_smul]
#print axioms residueMat_adj_scale
end RR1296D4B2ActualResidueAdjScale
